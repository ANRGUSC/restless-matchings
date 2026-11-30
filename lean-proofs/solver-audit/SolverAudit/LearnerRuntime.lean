import SolverAudit.LearnerInstalled

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime CorrectedPricing

abbrev DeploymentAt {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (x : ℕ) :=
  let E := Binary.engineEnvelope g X
  InstalledPlan g calls s fit r hr plan (E.queryWidth.eval ((Binary.finalQuerySize g X).eval
    ((learnerLayoutPolynomial g.B g.E).eval x))) (E.outputWidth.eval ((Binary.finalQuerySize g X).eval
    ((learnerLayoutPolynomial g.B g.E).eval x)))

/-- Bounds the real graph clock and final vector/table computations by
source parameters, and deploys that same plan in every slot. -/
def PlanExecutionWithCost {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (x : ℕ) (charge budget : ℕ)
    (start : DeploymentAt g calls s fit r hr plan x → ℕ := fun _ => 0)
    (ready : DeploymentAt g calls s fit r hr plan x → Prop := fun _ => True) : Prop :=
  let h := (learnerLayoutPolynomial g.B g.E).eval x
  let E := Binary.engineEnvelope g X
  let H := (Binary.finalQuerySize g X).eval h
  let a := fun j => let e := (edgeNumber m n).symm j; learnerLayout (fit e) (r e) (hr e) D
  let setup := setupPriceLoop (List.replicate (m+n) false) (List.replicate n false) T.bits
  let physical := Binary.engineGraphRunSetup g calls X h setup T.bits (leftIndex m n) (rightIndex m n) (observedMask m n) a
  let w := Binary.engineLane g X h (m*n)
  let grid := (Binary.loadLane w setup.grid).1
  physical.1.map (vertexPrices grid)=some plan.prices ∧
    ∃ installed : InstalledPlan g calls s fit r hr plan (E.queryWidth.eval H) (E.outputWidth.eval H),
      charge+(setup.cost+physical.2+Binary.laneSizeTicks E.outputWidth h (m*n) (m+n)+installed.work H)+start installed ≤ budget ∧
      PaddedSlotImplements plan.policy.selector (installed.tables H).1 ((slotPolynomial g).eval x) ∧
      WithSlotFeedback plan.policy.selector (installed.tables H).1 ((feedbackPolynomial g).eval x) ∧ ready installed

abbrev PlanExecution {m n D T : ℕ} (g : Binary.Engine) (calls : g.Calls)
    (s : Edge m n → ℕ) {ρ p₀ : ℚ} (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))) (x : ℕ) : Prop :=
  PlanExecutionWithCost g calls s fit r hr plan x 0 ((prepPolynomial g).eval x)

theorem planExecution (g : Binary.Engine) (calls : g.Calls) (m n S reward T : ℕ) [NeZero m] [NeZero n]
    (hmn : m ≤ n) (ρ p₀ : ℚ) (hp : 0 < p₀) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 < T)
    (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (r : ∀ e, Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (rewards : ∀ e i, scalarDigits (r e i) ≤ reward) (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (width : RedrawRuntime.outputWidth fit ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀)) :
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    ∀ plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e)),
      PlanExecution g calls s fit r hr plan (learnerInputSize m n S reward T ρ p₀) := by
  intro D plan
  let x := learnerInputSize m n S reward T ρ p₀
  let h := (learnerLayoutPolynomial g.B g.E).eval x
  let E := Binary.engineEnvelope g X
  let H := (Binary.finalQuerySize g X).eval h
  let b := E.queryWidth.eval H
  let B := E.outputWidth.eval H
  let a := fun j => let e := (edgeNumber m n).symm j; learnerLayout (fit e) (r e) (hr e) D
  let verts := List.replicate (m+n) false
  let deg := List.replicate n false
  let setup := setupPriceLoop verts deg T.bits
  let run := Binary.engineGraphRun g calls X h n T (leftIndex m n) (rightIndex m n) (observedMask m n) a
  let physical := Binary.engineGraphRunSetup g calls X h setup T.bits (leftIndex m n) (rightIndex m n) (observedMask m n) a
  let w := Binary.engineLane g X h (m*n)
  let W := (m+n+3)*(3*w+1)+3
  let grid := Word.ofNat w (Binary.graphGrid (m+n) n T)
  let U := Nat.clog 2 (2*T)
  have tbits : T ≤ 2^U := (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
  obtain ⟨nv,ne,delta,sz,dim,logb,fields⟩ := layoutForObservedFit m n S reward T g ρ p₀ h0 h1 ht s fit r hr width rewards
  have clock := learnerGraphExecution g calls m n S reward T hmn ρ p₀ h0 h1 ht s hs r hr rewards fit width plan
  obtain ⟨old,den,_,_,_,low,small,lane,rlane,_⟩ := pricingEnvelopeBound X (C g.B*(X+1)^g.E)
    Binary.normalizeWords.bound (Binary.rawWordClock g) (Binary.rawClock g) h (m+n) (m*n) n T U
    nv ne delta tbits (by simpa using logb)
  change Binary.graphGrid (m+n) n T ≤ 2^(E.queryWidth.eval h) at den
  change E.queryWidth.eval h ≤ E.outputWidth.eval h at low
  change E.outputWidth.eval h < w at small
  change w ≤ E.lane.eval h at lane
  change W ≤ E.residualLane.eval h at rlane
  have loaded : grid.value=Binary.graphGrid (m+n) n T :=
    fromNat_exact (den.trans_lt (Nat.pow_lt_pow_right (by decide) (low.trans_lt small)))
  have gp : 0 < grid.value := by rw [loaded]; exact pow_pos (by decide) _
  have finite : 0 < m+n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have bit := RedrawRuntime.Binary.bitval T
  have setupEq := Binary.engineGraphRunSetup_spec g calls X h verts deg T.bits (by simp [verts]) finite
    (by simpa only [bit] using ht) (leftIndex m n) (rightIndex m n) (observedMask m n) a
  simp only [deg,List.length_replicate,bit] at setupEq
  obtain ⟨pec,gridEq⟩ := setupEq
  change physical = (run.1,run.2+Binary.setupLaneCost (m+n) w W) at pec
  change (Binary.loadLane w setup.grid).1=grid at gridEq
  have same : run.1.map (vertexPrices grid)=some plan.prices := clock.1
  have id : physical.1.map (vertexPrices (Binary.loadLane w setup.grid).1)=some plan.prices := by
    rw [pec,gridEq]; exact same
  change _ ∧ _; refine ⟨id,?_⟩
  obtain ⟨p,wp,eqp⟩ : ∃ p, run.1=some p ∧ vertexPrices grid p=plan.prices := by
    cases eqn : run.1 with
    | none => simp [eqn] at same
    | some a => exact ⟨a,rfl,by simpa [eqn] using same⟩
  have hH : h ≤ H := by simp [H,Binary.finalQuerySize]; omega
  have Hb : H ≤ b := by dsimp [b,E,Binary.engineEnvelope,pricingEnvelope]; simp; omega
  have stateBound (e : Edge m n) : s e ≤ h := (Nat.le_succ _).trans ((hs e).trans sz)
  have sizes (e : Edge m n) : Binary.PriceLayout.outWidth g (s e) D b ≤ B :=
    (Binary.envelopeLayout (learnerLayout (fit e) (r e) (hr e) D) g X H 0
      ((stateBound e).trans hH) (dim.trans hH) (Nat.zero_le _)).1
  have weighted (e : Edge m n) (u v : Word w) :=
    (Binary.finalDyadicWork (learnerLayout (fit e) (r e) (hr e) D) g X
      (stateBound e) dim (fields e) lane u v grid gp).1
  have each (k : Fin (m+n)) : plan.prices[k] = (p[k].value:ℚ)/grid.value := by
    rw [←eqp]; simp [vertexPrices]
  have single (e : Edge m n) (k : Fin (m+n)) : (Fraction.ofRat plan.prices[k]).Fits b := by
    rw [each]
    simpa only [Word.zero_value,Nat.add_zero] using weighted e p[k] (Word.zero w)
  have left (i : Fin m) : (Fraction.ofRat (plan.out.left i)).Fits b := by
    rw [plan.left]; exact single (i,0) _
  have right (j : Fin n) : (Fraction.ofRat (plan.out.right j)).Fits b := by
    rw [plan.right]; exact single (0,j) _
  have fits (e : Edge m n) : (Fraction.ofRat (plan.out.left e.1+plan.out.right e.2)).Fits b := by
    rw [plan.left,plan.right,each,each,←add_div,←Nat.cast_add]
    exact weighted e _ _
  have field (e : Edge m n) := (learnerLayout (fit e) (r e) (hr e) D).inputBounds_mono (fields e) (hH.trans Hb)
  have posD : 0 < D := by
    dsimp only [D,executableCutoff]; rw [Nat.add_comm 1]; simp only [cutoffLoop]; split <;> omega
  obtain ⟨K,model,align,build,act⟩ := nativePriorityDeployment (h:=H) hmn g calls s hp h1 posD (ne.trans hH)
    (fun e => (stateBound e).trans hH) (dim.trans hH) fit r hr plan fits field sizes left right
  let installed : InstalledPlan g calls s fit r hr plan b B := ⟨K,model,align,fits,field,sizes⟩
  refine ⟨installed,?_,?_⟩
  · have lanes := Binary.setupLaneCost_le (m+n) w W h (E.lane.eval h) (E.residualLane.eval h) nv lane rlane
    have setCost := (priceLoopSetup verts deg T.bits (by simpa [verts] using finite)
      (by simpa only [bit] using ht)).2.2.2
    have digits : T.bits.length ≤ h+1 := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le_size tbits).trans (by simp [Nat.size_pow]; omega)
    simp only [verts,deg,List.length_replicate] at setCost
    change m+n ≤ h at nv
    change n ≤ h at delta
    have boot : setup.cost ≤ 300*(3*h+4)^2 := setCost.trans (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (by omega : m+n+n+T.bits.length+3 ≤ 3*h+4) 2))
    have sized := (Binary.laneSizeTicks_spec E.outputWidth h (m*n) (m+n) ne nv).1
    have graph : run.2 ≤ E.loopWork.eval h := by simpa only [Polynomial.eval_comp] using clock.2
    have init : installed.work H ≤ Binary.PriceLayout.setupBudget g H b B := build
    have fin := (Binary.PriceLayout.deployPolynomials_eval g E.queryWidth E.outputWidth H).1
    have polynomial : (prepPolynomial g).eval x =
        300*(3*h+4)^2+20*(h+1)^2*(E.residualLane.eval h+E.lane.eval h+1)^2+
          E.loopWork.eval h+(Binary.laneSizeClock E.outputWidth).eval h+Binary.PriceLayout.setupBudget g H b B := by
      simp only [prepPolynomial,learnerLanePolynomial,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one,Polynomial.eval_ofNat]
      rw [fin]
    simp only [Nat.zero_add,Nat.add_zero]
    change setup.cost+physical.2+Binary.laneSizeTicks E.outputWidth h (m*n) (m+n)+installed.work H ≤ _
    rw [polynomial,pec]; omega
  · have polynomial : (slotPolynomial g).eval x = paddedSlotBudget H (Binary.PriceLayout.finalWidth H b B) := by
      simp [slotPolynomial,paddedFinalPolynomial,paddedSlotBudget,Binary.PriceLayout.finalWidth,stateWidth,
        Polynomial.eval_comp,H,b,B,E,h]
    have deploy : PaddedSlotImplements plan.policy.selector (installed.tables H).1 ((slotPolynomial g).eval x) := polynomial ▸ act
    refine ⟨deploy,?_,True.intro⟩
    let finalW := Binary.PriceLayout.finalWidth H b B
    have lo : H < finalW := by dsimp only [finalW,Binary.PriceLayout.finalWidth]; omega
    have widthEq : finalW=(slotWidthPolynomial g).eval x := by
      simp [finalW,slotWidthPolynomial,finalSizePolynomial,Polynomial.eval_comp,Binary.PriceLayout.finalWidth,stateWidth,H,h,b,B,E]
    apply withSlotFeedback plan.policy.selector _ (slotWidthPolynomial g) (2*finalSizePolynomial g) (slotPolynomial g) _ _ widthEq.le _ deploy
    · apply Nat.one_lt_two_pow; omega
    · intro e; exact ((stateBound e).trans hH).trans_lt (lo.trans Nat.lt_two_pow_self)
    · simpa [finalSizePolynomial,Polynomial.eval_comp,H,h] using Nat.mul_le_mul_left 2 (ne.trans hH)

#print axioms planExecution
end RestlessMatchings.NativeSolver
