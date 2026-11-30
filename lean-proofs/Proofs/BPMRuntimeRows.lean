import Statements.BPMRuntimeRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Statements.Implementation.BPMRuntimeRows

namespace RestlessMatchings.Planning.BPMRuntime
namespace Fraction

end Fraction

theorem integerThresholdRows : IntegerThresholdRows := by
  intro s d b m c w v i hc hw hr hweight hv ht
  let terms := List.ofFn (rowTerm m v i)
  have hterm (j) : (rowTerm m v i j).Fits (3*b+1) :=
    ((hweight j).mul ((hv j).sub (hv i))).mono (by omega)
  have termValue (j) : (rowTerm m v i j).value = m.weight i j * (v j-v i) := by
    simp only [rowTerm, Fraction.value_mul, Fraction.value_sub (hv j).1 (hv i).1,
      Fraction.ofRat_value]
  have hterms : ∀ x ∈ terms, x.Fits (3*b+1) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hterm j
  have bounds (k : ℕ) : (accumulate (terms.drop k)).Fits ((s+1)*(3*b+2)) := by
    apply ((accumulate_spec _ _ (fun x hx => hterms x (List.mem_of_mem_drop hx))).1).mono
    simp [terms, Nat.sub_mul]
  have hD : (integerDrift m v i).Fits ((s+1)*(3*b+2)) := by simpa [terms, integerDrift] using bounds 0
  have driftValue : (integerDrift m v i).value = edgeDrift m v i := by
    rw [integerDrift, (accumulate_spec terms _ hterms).2]
    simp only [terms, List.map_ofFn, Function.comp_def, termValue, List.sum_ofFn, edgeDrift]
  refine ⟨bounds, driftValue, ?_, ?_⟩
  · intro t
    have left := (hc.add ((Fraction.ofNat_fits _ _ (ht t).2).mul hw)).sub hr
    exact (left.sub ((ht t).1.mul hD)).mono (by omega)
  · unfold integerThreshold thresholdFromDrift
    congr 1
    funext t
    let D := integerDrift m v i
    have hage := Fraction.ofNat_fits _ _ (ht t).2
    have prod := hage.mul hw
    have lhs := (hc.add prod).sub hr
    have rhs := (ht t).1.mul hD
    have hslack := lhs.sub rhs
    have val : (integerSlack m c w i D t).value =
        c + (m.age t:ℚ)*w - m.reward i - m.switch i t * edgeDrift m v i := by
      simp only [integerSlack, Fraction.value_sub lhs.1 rhs.1,
        Fraction.value_sub (hc.add prod).1 hr.1, Fraction.value_add hc.1 prod.1,
        Fraction.value_mul, Fraction.ofNat_value, Fraction.ofRat_value, D, driftValue]
    rw [← val]
    have denpos : (0:ℚ) < (integerSlack m c w i D t).denominator :=
      Nat.cast_pos.mpr hslack.1
    simp [Fraction.value, div_eq_zero_iff, denpos.ne', D]

#print axioms integerThresholdRows

end RestlessMatchings.Planning.BPMRuntime
