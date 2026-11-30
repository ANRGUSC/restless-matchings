import SolverAudit.GraphWords
import SolverAudit.FitLayout
import SolverAudit.FitInput
import SolverAudit.PriceCoordinates
import Proofs.RedrawRuntimeEnvelope
import Proofs.RedrawRuntimeModelBits

namespace RestlessMatchings.NativeSolver
open OAI.Optimization.LinearProgramming.RAM
open RedrawRegret RedrawFit RedrawRuntime MainRegret Prediction Planning

/-- The observed fit is marshalled using the same row and column numbers
as the registers read by the statistical policy. -/
def learnerLayout {s : ℕ} {ρ p₀ : ℚ} (fit : Fit (Fin (s+1)) ρ p₀) (r : Fin (s+1) → ℚ)
    (hr : UnitTest (fun i => (r i:ℝ))) (D : ℕ) : Binary.PriceLayout s D where
  model := fittedPriceInput fit r D
  rows := priceRows (s+1) D
  cols := priceCols (s+1)
  age d := Nat.le_add_left 1 d.val
  reward i := by change r i ≤ 1; exact_mod_cast (show (r i : ℝ) ≤ 1 from (hr i).2)

theorem layoutForObservedFit (m n S reward T : ℕ) (g : Binary.Engine) (ρ p₀ : ℚ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hT : 0 < T) {I : Type} [Fintype I]
    (s : I → ℕ) (fit : (i : I) → Fit (Fin (s i+1)) ρ p₀)
    (r : (i : I) → Fin (s i+1) → ℚ) (hr : ∀ i, UnitTest (fun j => (r i j:ℝ)))
    (width : RedrawRuntime.outputWidth fit ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀))
    (rewards : ∀ e i, scalarDigits (r e i) ≤ reward) :
    let x := learnerInputSize m n S reward T ρ p₀
    let h := (learnerLayoutPolynomial g.B g.E).eval x
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    m+n ≤ h ∧ m*n ≤ h ∧ n ≤ h ∧ S ≤ h ∧ D ≤ h ∧ Nat.clog 2 (2*T) ≤ h ∧
      ∀ e, (learnerLayout (fit e) (r e) (hr e) D).inputBounds h := by
  intro x h D
  obtain ⟨mn,edge,degree,size,age,logb,point⟩ := learnerLayoutBound m n S reward T g.B g.E ρ p₀ h0 h1 hT
  refine ⟨mn,edge,degree,size,age,logb,?_⟩
  intro e
  let a := reward+3+2*g.B*(fittingTapeBudget S T ρ p₀+1)^g.E
  have small (j : Fin (s e+1)) := point fit width e j
  have bounded : modelFieldWidth a D ≤ h := (small 0).1
  have base : a ≤ modelFieldWidth a D := by dsimp only [modelFieldWidth]; rw [Nat.add_mul]; omega
  have data (i j : Fin (s e+1)) (d : Fin D) :=
    fittedModelEncoding (s e+1) D a ρ p₀ (fit e) h1 (r e) i j d (small j).2.1 (small j).2.2
  have hd : 0 < D := by
    dsimp only [D,executableCutoff]
    rw [Nat.add_comm 1]
    simp only [cutoffLoop]
    split <;> omega
  refine ⟨fun j => (scalarFits _).mono ((rewards e j).trans ?_),?_,?_,?_⟩
  · exact (show reward ≤ a by dsimp only [a]; omega).trans (base.trans bounded)
  · intro i j
    exact ((data i j ⟨0,hd⟩).2.2.2.2.2.2.2.1).mono bounded
  · intro i d
    exact ((data i 0 d).2.2.2.2.2.2.1).mono bounded
  · intro d
    exact (data 0 0 d).2.2.2.2.2.2.2.2.1 |>.trans (Nat.pow_le_pow_right (by decide) bounded)

#print axioms layoutForObservedFit
end RestlessMatchings.NativeSolver
