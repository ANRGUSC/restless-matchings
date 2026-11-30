import Statements.RedrawFit
import Proofs.RedrawLP
import Proofs.Prediction

namespace RestlessMatchings.RedrawFit
open Prediction Estimation MainRegret
variable {S : Type} [Fintype S] [DecidableEq S]

private theorem count_sum (s a : S) (q : ℕ) (ys : Steps S q) (F : Finset S) :
    centered a (· ∈ F) 0 s q ys = ∑ j ∈ F, (count a j s q ys : ℝ) := by
  induction q generalizing s with
  | zero => simp [centered,count]
  | succ n ih =>
    rcases ys with ⟨y,ys⟩
    by_cases h : s=a <;> by_cases hy : y∈F <;>
      simp [centered,count,h,hy,indicator,ih,Finset.sum_add_distrib]

private theorem count_all (s a : S) (q : ℕ) (ys : Steps S q) :
    departures a s q ys = (∑ j, count a j s q ys : ℕ) := by
  induction q generalizing s with
  | zero => simp [departures,count]
  | succ n ih =>
    rcases ys with ⟨y,ys⟩
    by_cases h : s=a <;> simp [departures,count,h,indicator,ih,Finset.sum_add_distrib]

private theorem empirical_cast (s a j : S) (q : ℕ) (ys : Steps S q) :
    (empiricalMatrix s q ys a j : ℝ) =
      if (∑ k, count a k s q ys)=0 then (if a=j then 1 else 0)
      else (count a j s q ys : ℝ) / (∑ k, count a k s q ys : ℕ) := by
  by_cases zero : ∑ k, count a k s q ys = 0
  · simp only [empiricalMatrix,if_pos zero]
    split <;> simp
  · simp only [empiricalMatrix,if_neg zero]
    change (Rat.castHom ℝ) ((count a j s q ys : ℚ) / (∑ k, count a k s q ys : ℕ)) = _
    rw [map_div₀,map_natCast,map_natCast]

theorem empirical_subset (s a : S) (q : ℕ) (ys : Steps S q) (F : Finset S) :
    empirical a (· ∈ F) s q ys = ∑ j ∈ F, (empiricalMatrix s q ys a j : ℝ) := by
  by_cases zero : ∑ j, count a j s q ys = 0
  · simp [empirical,empirical_cast,count_all,zero,indicator]
  · simp only [empirical,empirical_cast,count_all,Nat.cast_eq_zero,if_neg zero,
      count_sum,div_eq_mul_inv,← Finset.sum_mul]

theorem empirical_mass (s a : S) (q : ℕ) (ys : Steps S q) :
    (∑ j, (empiricalMatrix s q ys a j : ℝ)) = 1 := by
  by_cases zero : ∑ j, count a j s q ys = 0
  · simp [empirical_cast,zero]
  · simp only [empirical_cast,if_neg zero,div_eq_mul_inv,← Finset.sum_mul]
    rw [← Nat.cast_sum]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr zero)

theorem probability_subset (μ : Law S) (F : Finset S) :
    probability μ (· ∈ F) = ∑ j ∈ F, probability μ (· = j) := by
  induction F using Finset.induction_on with
  | empty =>
    have hz : indicator (· ∈ (∅ : Finset S)) = fun _ => 0 := by ext x; simp [indicator]
    simp only [probability,hz,Law.constant,Finset.sum_empty]
  | @insert j F hj ih =>
    have hs : indicator (· ∈ insert j F) = fun x => indicator (· = j) x + indicator (· ∈ F) x := by
      funext x
      by_cases he : x=j
      · subst x; simp [indicator,hj]
      · simp [indicator,he]
    rw [Finset.sum_insert hj,← ih]
    exact (congrArg μ.mean hs).trans (μ.add _ _)

/-- For equal-mass rows, half the ℓ¹ error is exactly the least bound on
all subset errors. This identity connects the LP objective to RowsWithin. -/
theorem tv_iff_sets (p q : S → ℝ) (mass : ∑ j, p j = ∑ j, q j) (b : ℝ) :
    finiteRowTV p q ≤ b ↔ ∀ F : Finset S, |(∑ j ∈ F, p j)-(∑ j ∈ F, q j)| ≤ b := by
  let d := fun j => p j-q j
  have zero : ∑ j, d j = 0 := by simp [d,Finset.sum_sub_distrib,mass]
  have signed (F : Finset S) :
      (∑ j, (if j∈F then d j else -d j)) = 2*(∑ j ∈ F, d j) := by
    calc
      _ = ∑ j, 2 * (if j∈F then d j else 0) - ∑ j, d j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j∈F <;> simp [hj] <;> ring
      _ = _ := by rw [zero,sub_zero,← Finset.mul_sum]; simp
  constructor
  · intro h F
    rw [← Finset.sum_sub_distrib]
    change |∑ j ∈ F, d j| ≤ b
    have hab := Finset.abs_sum_le_sum_abs (fun j => if j∈F then d j else -d j) Finset.univ
    rw [signed F,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hab
    have eqabs (j : S) : |if j∈F then d j else -d j| = |d j| := by split <;> simp
    simp_rw [eqabs] at hab
    change (∑ j, |d j|)/2 ≤ b at h
    linarith
  · intro h
    let F := Finset.univ.filter (fun j => 0 ≤ d j)
    have ab (j : S) : |d j| = if j∈F then d j else -d j := by
      by_cases hj : 0 ≤ d j
      · simp [F,hj,abs_of_nonneg hj]
      · simp [F,hj,abs_of_neg (lt_of_not_ge hj)]
    have hf := (abs_le.mp (h F)).2
    rw [← Finset.sum_sub_distrib] at hf
    change (∑ j ∈ F, d j) ≤ b at hf
    change (∑ j, |d j|)/2 ≤ b
    simp_rw [ab]
    rw [signed]
    linarith

theorem Fit.singleton {ρ p₀ : ℚ} (v : Fit S ρ p₀) (i j : S) :
    probability (v.law i) (·=j) = entry (v.persistence:ℝ) (fun k => (v.weights k:ℝ)) i j := by
  simp [probability,Fit.law,Law.ofWeights,indicator,mul_ite]

theorem Fit.diameter {ρ p₀ : ℚ} (v : Fit S ρ p₀) (i k : S) :
    TVLe (v.law i) (v.law k) (ρ:ℝ) := by
  intro f hf
  have score (i : S) : (v.law i).mean f =
      (v.persistence:ℝ)*f i + ∑ j, (v.weights j:ℝ)*f j := by
    simp [Fit.law,Law.ofWeights,entry,add_mul,Finset.sum_add_distrib,ite_mul]
  rw [score i,score k,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg v.regular.1]
  have hdiff : |f i-f k| ≤ 1 := abs_le.mpr ⟨by linarith [(hf i).1,(hf k).2],by linarith [(hf i).2,(hf k).1]⟩
  exact (mul_le_mul_of_nonneg_left hdiff v.regular.1).trans (by simpa using v.regular.2.1)

theorem rationalFit [Nonempty S] (solver : RationalLPOptima) (data : S → S → ℚ) (ρ p₀ : ℚ)
    (t : ℝ) (ω : S → ℝ) (reg : Regular ρ p₀ t ω) :
    ∃ v : Fit S ρ p₀, ∀ a w, Regular ρ p₀ a w →
      maxTV data (v.persistence:ℝ) (fun j => (v.weights j:ℝ)) ≤ maxTV data a w := by
  obtain ⟨u,fu⟩ := (slice data ρ p₀ t ω _).mp ⟨reg,le_rfl⟩
  let c : Var S → ℚ := basis radius
  let A := fun r => (row data ρ p₀ r).1
  let b := fun r => (row data ρ p₀ r).2
  have lb (y : Var S → ℝ) (fy : Feasible data ρ p₀ y) : 0 ≤ evaluate c y := by
    have bound := (slice data ρ p₀ (y theta) (fun j => y (weight j)) (y radius)).mpr
      ⟨fun i j => y (error i j), coordinates y ▸ fy⟩
    let i : S := Classical.choice inferInstance
    have hz : 0 ≤ rowTV data (y theta) (fun j => y (weight j)) i :=
      div_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (by norm_num)
    simpa [c] using hz.trans ((Finset.le_sup' _ (Finset.mem_univ i)).trans bound.2)
  obtain ⟨x,fx,lower⟩ := solver (Var S) (Row S) A b c ⟨_,fu⟩ ⟨0,lb⟩
  let y := fun j => (x j:ℝ)
  have opt : Optimal data ρ p₀ y := by
    refine ⟨fx,fun w fw => ?_⟩
    have low : evaluate c y ≤ evaluate c w := lower w fw
    simpa [c] using low
  obtain ⟨hreg,_,nearest⟩ := decodeOptimal data ρ p₀ y opt
  exact ⟨⟨x theta,fun j => x (weight j),hreg⟩,nearest⟩

private theorem max_iff_sets [Nonempty S] (s : S) (q : ℕ) (ys : Steps S q)
    (ρ p₀ : ℚ) (t : ℝ) (w : S → ℝ) (reg : Regular ρ p₀ t w) (b : ℝ) :
    maxTV (empiricalMatrix s q ys) t w ≤ b ↔
    ∀ i (F : Finset S), |empirical i (· ∈ F) s q ys - ∑ j ∈ F, entry t w i j| ≤ b := by
  have rowBounds (i : S) : rowTV (empiricalMatrix s q ys) t w i ≤ b ↔
      ∀ F : Finset S, |empirical i (· ∈ F) s q ys - ∑ j ∈ F, entry t w i j| ≤ b := by
    have mass : ∑ j, entry t w i j = ∑ j, (empiricalMatrix s q ys i j:ℝ) := by
      rw [empirical_mass]
      simp [entry,Finset.sum_add_distrib,reg.2.2.2.1]
    have eqv := tv_iff_sets (entry t w i) (fun j => (empiricalMatrix s q ys i j : ℝ)) mass b
    simpa only [rowTV,finiteRowTV,empirical_subset,abs_sub_comm (∑ j ∈ _, (empiricalMatrix s q ys i j:ℝ))] using eqv
  constructor
  · intro hm i
    exact (rowBounds i).mp ((Finset.le_sup' _ (Finset.mem_univ i)).trans hm)
  · intro hs
    exact Finset.sup'_le _ _ (fun i _ => (rowBounds i).mpr (hs i))

theorem redrawNearestFit : RedrawNearestFit := by
  intro solver E S _ _ _ ρ p₀ P t w reg truth q
  choose fit best using fun (ω : Data S q) (e : E) =>
    rationalFit solver (empiricalMatrix (ω e).1 q (ω e).2) ρ p₀ (t e) (w e) (reg e)
  refine ⟨fit,fun ω e i j => ?_,fun ω e i j => (fit ω e).diameter i j,?_⟩
  · rw [Fit.singleton]
    exact (fit ω e).regular.2.2.2.2 i j
  · intro ω b hraw e i F
    let f := fit ω e
    have ht := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (t e) (w e) (reg e) b).mpr
      (fun k U => by
        have hk := hraw e k U
        simpa only [rawRows,rowProb,probability_subset,truth] using hk)
    have hf := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (f.persistence:ℝ) _ f.regular b).mp
      ((best ω e _ _ (reg e)).trans ht)
    change |empirical i (· ∈ F) (ω e).1 q (ω e).2-probability (f.law i) (· ∈ F)| ≤ b
    simpa only [probability_subset,Fit.singleton] using hf i F

#print axioms redrawNearestFit
end RestlessMatchings.RedrawFit
