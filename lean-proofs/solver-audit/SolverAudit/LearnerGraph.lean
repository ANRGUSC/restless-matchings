import SolverAudit.EngineGraphLoop
import SolverAudit.RedrawLayout
import Proofs.RedrawRuntimePriorityPlan
import Proofs.RedrawRuntimeDegree

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.RAM
open Planning MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction CostedLP

/-- A fitting oracle whose coordinates are exactly the serialized result
of the selected bit machine. Existence of a regular model is independent
of the empirical rows. -/
noncomputable def nativeFitVector (g : Binary.Engine) (calls : g.Calls) {s : ℕ} [NeZero s]
    (a : Fin s → Fin s → ℚ) (ρ p₀ : ℚ) (valid : ∃ t w, Regular ρ p₀ t (w : Fin s → ℝ)) :
    CertifiedFitVector a ρ p₀ := by
  let rows := fitRows s
  let cols := fitCols s
  let result := g.result (Fintype.card (Row (Fin s)),Fintype.card (Var (Fin s)),fitTape ρ p₀ a rows cols)
  refine ⟨fun j => Binary.readTable 0 result.1 (cols j),fun i => Binary.readTable 0 result.2 (rows i),?_⟩
  obtain ⟨_,_,_,_,_,cert,_⟩ := (calls.fit _ a ρ p₀ valid rows cols).2.1
  exact cert

noncomputable def nativeLearnerPrice (g : Binary.Engine) (calls : g.Calls) {s D : ℕ} {ρ p₀ : ℚ}
    (u : Fit (Fin (s+1)) ρ p₀) (r : Fin (s+1) → ℚ) (hr : UnitTest (fun i => (r i:ℝ)))
    (z : ℚ) (hz : 0 ≤ z) : EdgeOptimum (fittedPriceInput u r D) z := by
  let a := (learnerLayout u r hr D).answer g calls z hz
  exact ⟨a.x,a.y,a.correct⟩

theorem fitRegisterWidth (g : Binary.Engine) (calls : g.Calls) {m n : ℕ} [NeZero n] (S T : ℕ)
    (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S) (ρ p₀ : ℚ)
    (valid : ∀ e, ∃ t w, Regular ρ p₀ t (w : Fin (s e+1) → ℝ))
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let fit := fun e => (nativeFitVector g calls (RedrawRuntime.Binary.preparedMatrix (s e+1).bits
      (observedCounts hist e)) ρ p₀ (valid e)).fit
    RedrawRuntime.outputWidth fit ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀) := by
  intro fit
  have digits (e : Edge m n) (j : Var (Fin (s e+1))) :
      let a := RedrawRuntime.Binary.preparedMatrix (s e+1).bits (observedCounts hist e)
      ratBits ((nativeFitVector g calls a ρ p₀ (valid e)).point j) ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀) := by
    intro a
    have size : totalBits (fitTape ρ p₀ a (fitRows _) (fitCols _)) ≤ fittingTapeBudget S T ρ p₀ := by
      dsimp only [a]
      rw [preparedObserved hist e]
      apply (nativeFittingSizeAny _ n T ρ p₀ (Nat.pos_of_ne_zero (NeZero.ne n)) (hist e).1 (hist e).2 _ _).trans
      dsimp only [fittingTapeBudget,fitScalarBudget]; gcongr <;> apply hs
    apply ((calls.fit _ a ρ p₀ (valid e) (fitRows _) (fitCols _)).2.2.1 j).trans
    change polyBound g.B g.E (totalBits (fitTape ρ p₀ a (fitRows _) (fitCols _))) ≤ _
    dsimp only [polyBound]; gcongr
  have width (q : ℚ) : RedrawRuntime.rationalWidth q ≤ ratBits q := by
    have small (n : ℕ) : n.size ≤ n.log2+1 := by
      rw [Nat.size_le,Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _
    unfold RedrawRuntime.rationalWidth ratBits
    exact max_le (by have := small q.num.natAbs; omega) (by have := small q.den; omega)
  apply Finset.sup_le
  intro e _
  refine max_le ((width _).trans (digits e theta)) (Finset.sup_le ?_)
  intro j _
  exact (width _).trans (digits e (weight j))

/-- The priced plan from the regret theorem is an output of the counted
binary graph loop. The time polynomial depends only on the fixed engine. -/
theorem learnerGraphExecution (g : Binary.Engine) (calls : g.Calls) (m n S reward T : ℕ) [NeZero m] [NeZero n]
    (hmn : m ≤ n) (ρ p₀ : ℚ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 < T)
    (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (r : (e : Edge m n) → Fin (s e+1) → ℚ) (hr : ∀ e, UnitTest (fun i => (r e i:ℝ)))
    (rewards : ∀ e i, scalarDigits (r e i) ≤ reward) (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
    (width : RedrawRuntime.outputWidth fit ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀)) :
    let x := learnerInputSize m n S reward T ρ p₀
    let h := (learnerLayoutPolynomial g.B g.E).eval x
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    let a := fun j => let e := (edgeNumber m n).symm j; learnerLayout (fit e) (r e) (hr e) D
    let grid := BPMRuntime.Word.ofNat (Binary.engineLane g X h (m*n)) (Binary.graphGrid (m+n) n T)
    let out := Binary.engineGraphRun g calls X h n T (leftIndex m n) (rightIndex m n) (observedMask m n) a
    ∀ plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e)),
      out.1.map (BPMRuntime.vertexPrices grid) = some plan.prices ∧
      out.2 ≤ ((Binary.engineEnvelope g X).loopWork.comp (learnerLayoutPolynomial g.B g.E)).eval x := by
  intro x h D a grid out plan
  obtain ⟨nv,ne,deg,sz,dim,logb,field⟩ := layoutForObservedFit m n S reward T g ρ p₀ h0 h1 ht
    s fit r hr width rewards
  obtain ⟨matrix,flag,degree⟩ := learnerIncidence m n hmn
  let U := Nat.clog 2 (2*T)
  have tbits : T ≤ 2^U := (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have loop := Binary.engineGraphLoop g calls X h n T U (leftIndex m n) (rightIndex m n) (observedMask m n)
    a nv ne deg (fun j => (Nat.le_succ _).trans ((hs _).trans sz)) (fun _ => dim)
    (fun j => field _) ht tbits (by simpa using logb) flag degree
  have M : ((BPMRuntime.graphIncidence (leftIndex m n) (rightIndex m n)).map (Int.cast : ℤ → ℚ)) =
      RedrawRuntime.graphIncidence m n := funext fun i => funext (matrix i)
  refine ⟨loop.1.trans ?_,?_⟩
  · rw [M]
    exact plan.iteration
  · simpa only [Polynomial.eval_comp] using loop.2.1

#print axioms learnerGraphExecution
end RestlessMatchings.NativeSolver
