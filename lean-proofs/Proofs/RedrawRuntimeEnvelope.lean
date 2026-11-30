import Statements.RedrawRuntimeEnvelope
import Proofs.RedrawRuntimeRelaxation
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RestlessMatchings.RedrawRuntime
open RedrawFit Polynomial

theorem scalarDigits_width (q : ℚ) : scalarDigits q ≤ 3+2*rationalWidth q := by
  have small (n : ℕ) : n.log2 ≤ n.size := by
    rw [Nat.log2_eq_log_two]
    by_cases h : n=0
    · simp [h]
    · exact (Nat.log_lt_of_lt_pow h (Nat.lt_size_self n)).le
  simp only [scalarDigits,rationalWidth]
  have n := small q.num.natAbs
  have d := small q.den
  omega

theorem learnerLayoutBound : LearnerLayoutBound := by
  intro m n S reward T B E ρ p₀ h0 h1 hT
  intro x h D R V tape
  have hx : m+n ≤ x ∧ S ≤ x ∧ reward ≤ x ∧ scalarDigits ρ ≤ x ∧ scalarDigits p₀ ≤ x ∧
      ⌈(1-(ρ:ℝ))⁻¹⌉₊ ≤ x ∧ Nat.clog 2 (2*T) ≤ x := by
    dsimp only [x,learnerInputSize]; omega
  obtain ⟨mn,hs,hr,cr,cp,ct,ht⟩ := hx
  have hm : m ≤ x := by omega
  have hn : n ≤ x := by omega
  let dx := 1+x*x
  have hd : D ≤ dx := (cutoffByParameters ρ T h0 h1 hT).trans
    (Nat.add_le_add_left (Nat.mul_le_mul ct ht) 1)
  let rx := 3*x^2+2*x+4
  let vx := x^2+x+2
  let tx := (rx*vx+rx+vx)*(9+6*x)
  have r : R ≤ rx := by dsimp only [R,rx]; gcongr
  have v : V ≤ vx := by dsimp only [V,vx]; gcongr
  have small : fitScalarBudget S T ρ p₀ ≤ 9+6*x := by dsimp only [fitScalarBudget]; omega
  have tapeCap : tape ≤ tx := by dsimp only [tape,tx]; gcongr
  let a := reward+3+2*B*(tape+1)^E
  let b := x+3+2*B*(tx+1)^E
  have ab : a ≤ b := by dsimp only [a,b]; gcongr
  have cap : modelFieldWidth a D ≤ (dx+2)*b+dx+2 := by dsimp only [modelFieldWidth]; gcongr
  have H : h = x+x*x+dx+(dx+2)*b+dx+2 := by
    simp [h,learnerLayoutPolynomial,rx,vx,tx,dx,b]
  have edges := Nat.mul_le_mul hm hn
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro I _ s fit width e j
  have top : max (rationalWidth (fit e).persistence)
      (Finset.univ.sup fun k => rationalWidth ((fit e).weights k)) ≤ outputWidth fit :=
    Finset.le_sup (f:=fun z => max (rationalWidth (fit z).persistence)
      (Finset.univ.sup fun k => rationalWidth ((fit z).weights k))) (Finset.mem_univ e)
  have pers := ((le_max_left _ _).trans top).trans width
  have wg := ((Finset.le_sup (f:=fun k => rationalWidth ((fit e).weights k))
    (Finset.mem_univ j)).trans ((le_max_right _ _).trans top)).trans width
  have sp := scalarDigits_width (fit e).persistence
  have sw := scalarDigits_width ((fit e).weights j)
  have identity : 2*B*(tape+1)^E = 2*(B*(tape+1)^E) := Nat.mul_assoc _ _ _
  exact ⟨by change modelFieldWidth a D ≤ h; omega,by omega,by omega⟩

#print axioms learnerLayoutBound
end RestlessMatchings.RedrawRuntime
