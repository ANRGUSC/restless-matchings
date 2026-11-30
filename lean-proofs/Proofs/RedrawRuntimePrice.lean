import Statements.RedrawRuntimePrice
import Proofs.RedrawRuntimeKernel

namespace RestlessMatchings.RedrawRuntime
open Prediction Estimation RedrawFit Binary Planning

private theorem fitted_probability {s : ℕ} [NeZero s] {ρ p₀ : ℚ} (fit : Fit (Fin s) ρ p₀)
    (hρ : ρ < 1) (i j : Fin s) (d : ℕ) :
    probability (predict fit.law (Law.point i) d) (·=j) =
      (if i=j then 1 else 0)*(fit.persistence : ℝ)^d +
      (1-(fit.persistence:ℝ)^d)*((fit.weights j:ℝ)/(1-(fit.persistence:ℝ))) := by
  have tlt : (fit.persistence : ℝ) < 1 := fit.regular.2.1.trans_lt (by exact_mod_cast hρ)
  have nz := ne_of_gt (sub_pos.mpr tlt)
  induction d with
  | zero => simp [probability,predict,Law.point,indicator]
  | succ d ih =>
    let μ := predict fit.law (Law.point i) d
    have one (x : Fin s) : probability (fit.law x) (·=j) =
        (fit.persistence:ℝ)*indicator (·=j) x+(fit.weights j:ℝ) := by
      rw [Fit.singleton]; by_cases same : x=j <;> simp [entry,indicator,same]
    change μ.mean (fun x => probability (fit.law x) (·=j)) = _
    simp only [one,Law.add,Law.scale,Law.constant]
    change _*probability (predict fit.law (Law.point i) d) (·=j)+_ = _
    rw [ih,pow_succ]
    field_simp
    ring

theorem kernelToPriceLP : KernelToPriceLP := by
  intro s D _ ρ p₀ fit hρ enc r price i j d
  let age := d.val+1
  let θ := enc.persistence
  let ω := enc.weights j
  let w := θ.numerator.length+θ.denominator.length+ω.numerator.length+ω.denominator.length
  have kernel := (fittedKernelRuntime (Fin s) fit i j θ ω w age enc.persistence_eq
    (enc.weights_eq j) enc.persistence_pos (enc.weights_pos j) (by dsimp [w]; omega)
    (by dsimp [w]; omega) (by dsimp [w]; omega) (by dsimp [w]; omega)).1
  have head := congrArg List.head? kernel
  rw [List.range_succ (n:=age),List.reverse_append] at head
  let cell := (tableAt enc age i j).current.ratio
  have val : (cell : ℝ) = probability (predict fit.law (Law.point i) age) (·=j) := by
    simpa only [cell,tableAt,θ,ω,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.map_cons,List.head?_cons,Option.some.injEq] using head
  have hsum : (∑ k, fit.weights k) = 1-fit.persistence := by
    apply Rat.cast_injective (α:=ℝ)
    change (Rat.castHom ℝ) (∑ k, fit.weights k) = _
    rw [map_sum]
    simpa using fit.regular.2.2.2.1
  have lt : fit.persistence < 1 := by
    have := fit.regular.2.1.trans_lt (by exact_mod_cast hρ : (ρ:ℝ)<1)
    exact_mod_cast this
  have mass : (∑ k, fit.weights k/(1-fit.persistence)) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,hsum,mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr lt))]
  refine ⟨by simp [LocalLP.row,fittedPriceInput],?_,rfl⟩
  change (1-fit.persistence^age)*(fit.weights j/(1-fit.persistence)-
    (if j=i then ∑ k, fit.weights k/(1-fit.persistence) else 0)) = cell - _
  rw [mass]
  have closed := val.trans (fitted_probability fit hρ i j age)
  have rational : cell = (if i=j then 1 else 0)*fit.persistence^age+
      (1-fit.persistence^age)*(fit.weights j/(1-fit.persistence)) := by
    by_cases h : i=j <;> simp only [h,if_true,if_false] at closed ⊢ <;> exact_mod_cast closed
  rw [rational]
  by_cases h : i=j
  · subst j; simp; ring
  · simp [h,Ne.symm h]

#print axioms kernelToPriceLP
end RestlessMatchings.RedrawRuntime
