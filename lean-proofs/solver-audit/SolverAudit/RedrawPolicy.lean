import SolverAudit.Applications
import SolverAudit.Simulation
import SolverAudit.FitInput
import Proofs.RedrawRuntimeEndToEnd

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open RedrawRuntime RedrawRegret RedrawFit CostedLP MainRegret Planning Prediction Estimation
open Binary CorrectedPricing Planning.BPM

/-- An explicit finite-register execution for the polynomial instruction
budget. The interpreter stays at a halted frame for all remaining steps. -/
def solverFrame (p : Program) (C e m d : ℕ) (input : List ℚ) : Frame :=
  let fuel := polyBound C e (m+d)
  let cap := 1+programLiterals p+programAddressBound p+m+d+fuel
  (Frame.step p)^[fuel] (snapshot cap (start [m,d] input))

private theorem frame_values {p C e B E} {I V : Type} [Fintype I] [Fintype V] {m d}
    {rows : I ≃ Fin m} {cols : V ≃ Fin d} {A : Matrix I V ℚ} {b : I → ℚ} {c : V → ℚ}
    {good : (V → ℚ) → Prop} (h : returns p C e B E rows cols A b c good) :
    let input := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
    let f := solverFrame p C e m d input
    f.tag=2 ∧ OptimalOutput A b c (fun j => f.data (cols j).val)
      (fun i => f.data (d+(rows i).val)) ∧
      (∀ j, ratBits (f.data (cols j).val) ≤ polyBound B E (totalBits input)) := by
  let input := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let fuel := polyBound C e (m+d)
  let cap := 1+programLiterals p+programAddressBound p+m+d+fuel
  obtain ⟨k,t,trace,time,space,_,tag,cert,_⟩ := h
  have past := traceSnapshots trace (n:=cap) (by dsimp [cap]; omega)
    (by change k ≤ fuel at time; dsimp [cap]; omega) (Fin.last k)
  let last := t (Fin.last k)
  have stop : (snapshot cap last).tag=2 := by simp [snapshot,Frame.tag,last,tag]
  have fixed : Frame.step p (snapshot cap last) = snapshot cap last := by simp [Frame.step,stop]
  have endEq : solverFrame p C e m d input = snapshot cap last := by
    change (Frame.step p)^[fuel] _ = _
    change k ≤ fuel at time
    rw [show fuel=(fuel-k)+k by omega,Function.iterate_add_apply]
    change (Frame.step p)^[fuel-k] ((Frame.step p)^[(Fin.last k).val] _) = _
    rw [past,Function.iterate_fixed fixed]
  have read (j : ℕ) (hj : j<cap) : (solverFrame p C e m d input).data j = last.data j := by
    rw [endEq]
    simp only [Frame.data,Frame.values,snapshot,readTable,List.headD_eq_head?_getD,List.head?_drop,
      List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa using hj)]; simp
  have point : (fun j => (solverFrame p C e m d input).data (cols j).val) =
      readVector last 0 d ∘ cols := by
    funext j
    have small := (cols j).isLt
    simpa only [Function.comp_apply,readVector,Nat.zero_add] using read (cols j).val (by dsimp [cap]; omega)
  have dual : (fun i => (solverFrame p C e m d input).data (d+(rows i).val)) =
      readVector last d m ∘ rows := by
    funext i
    have small := (rows i).isLt
    exact read _ (by dsimp [cap]; omega)
  refine ⟨show (solverFrame p C e m d input).tag=2 from endEq ▸ stop,?_,?_⟩
  · change OptimalOutput A b c
      (fun j => (solverFrame p C e m d input).data (cols j).val)
      (fun i => (solverFrame p C e m d input).data (d+(rows i).val))
    rw [point,dual]; exact cert
  · intro j
    change ratBits ((solverFrame p C e m d input).data (cols j).val) ≤ _
    rw [read _ (by have := (cols j).isLt; dsimp [cap]; omega)]
    exact space _ _

/-- No search for an equivalence is needed to enumerate these physical
tapes. Numbering the coordinate space uses only finite products and sums. -/
def fitCols (s : ℕ) : Var (Fin s) ≃ Fin (Fintype.card (Var (Fin s))) :=
  ((finTwoEquiv.symm.sumCongr ((Equiv.refl _).sumCongr finProdFinEquiv)).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [Var,Fintype.card_sum,Fintype.card_prod])))

def fitRows (s : ℕ) : Row (Fin s) ≃ Fin (Fintype.card (Row (Fin s))) :=
  ((Equiv.refl _).sumCongr
    ((((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv).sumCongr
      (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [Row,Fintype.card_sum,Fintype.card_prod])))

def priceCols (s : ℕ) : Option (Fin s) ≃ Fin (Fintype.card (Option (Fin s))) :=
  (finSuccEquiv s).symm.trans (finCongr (by simp))

def priceRows (s D : ℕ) : Option (Fin s × Fin D) ≃ Fin (Fintype.card (Option (Fin s × Fin D))) :=
  (finProdFinEquiv.optionCongr.trans (finSuccEquiv (s*D)).symm).trans
    (finCongr (by simp [Fintype.card_prod]))

def priceFrame (p : Program) (C e : ℕ) {s D : ℕ} (model : LocalLP.Input (Fin s) (Fin D)) (z : ℚ) :=
  let rows := priceRows s D
  let cols := priceCols s
  let input := lpInput ((priceMatrix model z).submatrix rows.symm cols.symm)
    (priceRhs model z ∘ rows.symm) ++ List.ofFn (minimize none ∘ cols.symm)
  solverFrame p C e (Fintype.card (Option (Fin s × Fin D))) (Fintype.card (Option (Fin s))) input

def fitFrame (p : Program) (C e : ℕ) {s : ℕ} (ρ p₀ : ℚ) (data : Fin s → Fin s → ℚ) :=
  solverFrame p C e (Fintype.card (Row (Fin s))) (Fintype.card (Var (Fin s)))
    (fitTape ρ p₀ data (fitRows s) (fitCols s))

/-- Every graph query executes the same finite register program on the
edge's native LP tape and reads the actual excess-price coordinate. -/
def graphOracle (p : Program) (C k : ℕ) {m n : ℕ} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
    (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
    (r : (e : Edge m n) → Fin (s e+1) → ℚ) (D : ℕ) (j : Fin (m*n)) (z : ℚ) :=
  let e := (edgeNumber m n).symm j
  (priceFrame p C k (fittedPriceInput (fit e) (r e) D) (max z 0)).data
    ((priceCols (s e+1)) none).val

def LearnerCalls (p : Program) (C k B E : ℕ) : Prop :=
  (∀ (s : ℕ) [NeZero s] (a : Fin s → Fin s → ℚ) (ρ p₀ : ℚ),
    (∃ t w, Regular ρ p₀ t (w : Fin s → ℝ)) →
    returns p C k B E (fitRows s) (fitCols s) (fitMatrix a ρ p₀) (fitRhs a ρ p₀) (minimize radius)
      (fun x => Optimal a ρ p₀ (fun j => (x j:ℝ)))) ∧
  ∀ (s D : ℕ) (m : LocalLP.Input (Fin s) (Fin D)) (z : ℚ),
    (∀ d, 1 ≤ m.age d) → (∀ i, m.reward i ≤ 1) → 0 ≤ z →
    returns p C k B E (priceRows s D) (priceCols s) (priceMatrix m z) (priceRhs m z) (minimize none)
      (fun x => LocalLP.LPFeasible m z (x none:ℝ) (fun j => (x (some j):ℝ)) ∧
        ∀ w v, LocalLP.LPFeasible m z w v → (x none:ℝ) ≤ w)

private theorem tapeBudget_mono {s S : ℕ} (h : s ≤ S) (T : ℕ) (ρ p₀ : ℚ) :
    fittingTapeBudget s T ρ p₀ ≤ fittingTapeBudget S T ρ p₀ := by
  dsimp only [fittingTapeBudget,fitScalarBudget]
  gcongr

private theorem ratWidth (x : ℚ) : RedrawRuntime.rationalWidth x ≤ ratBits x := by
  have bound (z : ℕ) : z.size ≤ z.log2+1 := by
    rw [Nat.size_le,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  unfold RedrawRuntime.rationalWidth ratBits
  exact max_le (by have := bound x.num.natAbs; omega) (by have := bound x.den; omega)

/-- The deployed learner reads the specified native program's registers. -/
def PolicyFromProgram (p : Program) (steps exponent width widthExponent : ℕ) : Prop :=
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : ℕ) (p₀ ρ : ℚ), 0 < S → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (s : Edge m n → ℕ), (∀ e, s e+1 ≤ S) →
    (∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ)) →
    ∀ (r : (e : Edge m n) → Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
      (T : ℕ), 0 < T →
    let q := (executableCover n T).1
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    ∃ (fit : Data (fun e => Fin (s e+1)) q → (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
      (policy : (h : Data (fun e => Fin (s e+1)) q) → FittedSchedule
        (fittedChannels (fun e => (fit h e).law) (fun e i => (r e i:ℝ)) hr D) (p₀:ℝ) (T:ℝ)⁻¹),
    (∀ h e, let data := RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts h e)
      let f := fitFrame p steps exponent ρ p₀ data
      f.tag=2 ∧ (fit h e).persistence = f.data (fitCols (s e+1) theta).val ∧
        ∀ j, (fit h e).weights j = f.data (fitCols (s e+1) (weight j)).val) ∧
    (∀ h, ∃ prices : Vector ℚ (m+n),
      priceRun (graphIncidence m n) (graphOracle p steps exponent (fit h) r D) n T = some prices ∧
      ∃ out : FinalPriceOutputs s (fit h) r D (T:ℝ)⁻¹,
        (∀ i, out.left i = prices[vertexNumber m n (.inl i)]) ∧
        (∀ j, out.right j = prices[vertexNumber m n (.inr j)]) ∧
        (∀ e, let f := priceFrame p steps exponent (fittedPriceInput (fit h e) (r e) D)
                (out.left e.1+out.right e.2)
          f.tag=2 ∧ ∀ j, out.primal e j = f.data ((priceCols (s e+1)) j).val) ∧
        (∀ e, (policy h).price.w e = (out.primal e none:ℝ)) ∧
        (∀ e i, (policy h).price.threshold e i = out.threshold e i) ∧ ImplementsGreedy (policy h).selector) ∧
    (∀ (P : Kernel (fun e => Fin (s e+1))) (θ : Edge m n → ℝ) (w : (e : Edge m n) → Fin (s e+1) → ℝ),
      (∀ e, Regular ρ p₀ (θ e) (w e)) →
      (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
      ∀ (prior : (e : Edge m n) → Law (Fin (s e+1)))
        (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior (fun e i => (r e i:ℝ))) P))),
      v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior (fun e i => (r e i:ℝ)) hr T q D fit policy
        ≤ C₀*correctedGrowth T) ∧
    ∀ h, let w := polyBound width widthExponent (fittingTapeBudget S T ρ p₀)
      RedrawRuntime.outputWidth (fit h) ≤ w ∧
      constructionCost (observedCounts h) (fit h) D ≤ Fintype.card (Edge m n)*S*
      (RedrawRuntime.Binary.rowBudget S (1+Nat.clog 2 (2*T)) +
       S*RedrawRuntime.Binary.tableBudget w D)

/-- One native LP program provides all fits, iterative prices and final
edge weights for the scheduled policy in the one-third regret theorem. -/
def NativeRedrawPolicy : Prop :=
  ∃ (p : Program) (C k B E : ℕ), LearnerCalls p C k B E ∧ PolicyFromProgram p C k B E

theorem policyFromLearnerCalls {p : Program} {steps k B E : ℕ} (calls : LearnerCalls p steps k B E) :
    PolicyFromProgram p steps k B E := by
  intro m n _ _ hmn S p₀ ρ hS hp h0 h1
  obtain ⟨C,positive,learner⟩ := redrawWithExactLP m n hmn S p₀ ρ hS hp h0 h1
  refine ⟨C,positive,?_⟩
  intro s bound feasible r hr T hT
  let D := (executableCutoff ρ.num.natAbs ρ.den T).1
  have fcert (e : Edge m n) (a : Fin (s e+1) → Fin (s e+1) → ℚ)
      (valid : ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ)) :=
    frame_values (calls.1 _ a ρ p₀ valid)
  let fitCall (e : Edge m n) (a : Fin (s e+1) → Fin (s e+1) → ℚ)
      (valid : ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ)) : CertifiedFitVector a ρ p₀ :=
    ⟨_,_,(fcert e a valid).2.1⟩
  have pcert (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) (e : Edge m n) (z : ℚ) (hz : 0 ≤ z) :=
    frame_values (calls.2 _ _ (fittedPriceInput (u e) (r e) D) z (fun d => Nat.le_add_left 1 d.val)
      (fun i => by
        change r e i ≤ 1
        exact_mod_cast (show (r e i : ℝ) ≤ 1 from (hr e i).2)) hz)
  let priceCall (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) (e : Edge m n) (z : ℚ)
      (hz : 0 ≤ z) : EdgeOptimum (fittedPriceInput (u e) (r e) D) z :=
    ⟨_,_,(pcert u e z hz).2.1⟩
  obtain ⟨fit,policy,fvals,priced,regret,budget⟩ :=
    learner s bound feasible r hr T hT fitCall priceCall
  refine ⟨fit,policy,?_,?_,regret,?_⟩
  · intro h e
    exact ⟨(fcert e _ (feasible e)).1,fvals h e⟩
  · intro h
    obtain ⟨v,it,out,leq,req,peq,weight,threshold,_,greedy⟩ := priced h
    refine ⟨v,it,out,leq,req,?_,weight,threshold,greedy⟩
    intro e
    refine ⟨(pcert (fit h) e _ (add_nonneg (out.left_nonneg _) (out.right_nonneg _))).1,?_⟩
    intro j
    exact congrFun (peq e) j
  · intro hist
    let w := polyBound B E (fittingTapeBudget S T ρ p₀)
    have each (e : Edge m n) (j : Var (Fin (s e+1))) :
        let a := RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)
        ratBits ((fitCall e a (feasible e)).point j) ≤ w := by
      let a := RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)
      have size : totalBits (fitTape ρ p₀ a (fitRows _) (fitCols _)) ≤ fittingTapeBudget S T ρ p₀ := by
        change totalBits (fitTape ρ p₀ (RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e))
          (fitRows _) (fitCols _)) ≤ _
        rw [preparedObserved hist e]
        exact (nativeFittingSizeAny _ n T ρ p₀ (Nat.pos_of_ne_zero (NeZero.ne n))
          (hist e).1 (hist e).2 (fitRows _) (fitCols _)).trans (tapeBudget_mono (bound e) T ρ p₀)
      apply ((fcert e a (feasible e)).2.2 j).trans
      change polyBound B E (totalBits (fitTape ρ p₀ a (fitRows _) (fitCols _))) ≤
        polyBound B E (fittingTapeBudget S T ρ p₀)
      unfold polyBound; gcongr
    have width : RedrawRuntime.outputWidth (fit hist) ≤ w := by
      apply Finset.sup_le
      intro e _
      apply max_le
      · rw [(fvals hist e).1]; exact (ratWidth _).trans (each e theta)
      · apply Finset.sup_le
        intro j _
        rw [(fvals hist e).2 j]; exact (ratWidth _).trans (each e (weight j))
    refine ⟨width,(budget hist).trans ?_⟩
    dsimp only [RedrawRuntime.Binary.tableBudget]
    gcongr

theorem nativeRedrawPolicy (available : PricingAndFittingRuns) : NativeRedrawPolicy := by
  obtain ⟨p,C,k,B,E,pricing,fitting⟩ := available
  have calls : LearnerCalls p C k B E :=
    ⟨fun _ _ a ρ p₀ v => fitting _ a ρ p₀ v _ _,
      fun _ _ m z age reward pos => pricing _ _ m z age reward pos _ _⟩
  exact ⟨p,C,k,B,E,calls,policyFromLearnerCalls calls⟩

#print axioms policyFromLearnerCalls
#print axioms nativeRedrawPolicy

end RestlessMatchings.NativeSolver
