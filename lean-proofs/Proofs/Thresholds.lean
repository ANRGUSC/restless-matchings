import Statements.Thresholds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RestlessMatchings.Planning.ThresholdData

open scoped BigOperators
variable {S D : Type} [Fintype S] [Fintype D]
variable (K : ThresholdData S D)

private def AtEndpoints (c w : ℝ) (v : S → ℝ) : Prop :=
  ∀ i d, 0 ≤ K.slack c w v i (K.age d)

private def Strict (c w : ℝ) (v : S → ℝ) (i : S) : Prop :=
  ∀ d, 0 < K.slack c w v i (K.age d)

/-- The dual inequality is affine between endpoints, and a constant tail
can only increase its time-price side. -/
private theorem extend_endpoints (c w : ℝ) (v : S → ℝ) (hw : 0 ≤ w)
    (he : K.AtEndpoints c w v) : K.Feasible c w v := by
  intro i n hn
  obtain ⟨l, u, θ, hθ, hθ', hage, hf⟩ := K.endpoints i n hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hθ') (he i l)
  have h₂ := mul_nonneg hθ (he i u)
  have h₃ := mul_le_mul_of_nonneg_right hage hw
  dsimp only [slack] at h₁ h₂ ⊢
  rw [hf]
  linarith

private theorem positive_floor {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ _)⟩

private noncomputable def lowered [DecidableEq S] (v : S → ℝ) (s : S) (ε : ℝ) (i : S) : ℝ :=
  v i - if i = s then ε else 0

private theorem drift_lowered [DecidableEq S] (v : S → ℝ) (s i : S) (ε : ℝ) :
    K.drift (lowered v s ε) i = K.drift v i - K.weight i s * ε +
      (∑ j, K.weight i j) * (if i = s then ε else 0) := by
  calc
    _ = ∑ j, (K.weight i j * (v j - v i) -
        (if j = s then K.weight i s * ε else 0) +
        K.weight i j * (if i = s then ε else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = s
      · subst j
        by_cases hi : i = s <;> simp [lowered, hi] <;> ring
      · simp only [lowered, if_neg hj]
        ring
    _ = _ := by simp [drift, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Move a positive amount of potential away from a fully slack state.
Strict rows persist and all its positive-arc predecessors become strict. -/
private theorem move_slack (c w : ℝ) (v : S → ℝ) (s : S) (feas : K.AtEndpoints c w v)
    (hs : K.Strict c w v s) :
    ∃ v', K.AtEndpoints c w v' ∧
      (∀ i, K.Strict c w v i → K.Strict c w v' i) ∧
      (∀ i, 0 < K.weight i s → K.Strict c w v' i) := by
  classical
  letI : Nonempty D := ⟨K.first⟩
  let cost := fun d => K.factor s (K.age d) * ∑ j, K.weight s j
  have positiveFactor (i : S) (d : D) : 0 < K.factor i (K.age d) :=
    (K.factor_pos i).trans_le (K.factor_mono i (by simp) (K.age_pos d) (K.age_pos d))
  have hcost (d : D) : 0 ≤ cost d :=
    mul_nonneg (positiveFactor s d).le (Finset.sum_nonneg fun j _ => K.weight_nonneg s j)
  obtain ⟨ε, hε, hsmall⟩ := positive_floor
    (fun d => K.slack c w v s (K.age d) / (1 + cost d))
    (fun d => div_pos (hs d) (by linarith [hcost d]))
  let v' := lowered v s ε
  have same (d : D) : 0 < K.slack c w v' s (K.age d) := by
    have h₁ := (le_div_iff₀ (by linarith [hcost d] : 0 < 1 + cost d)).mp (hsmall d)
    have h₂ := mul_nonneg (positiveFactor s d).le (mul_nonneg (K.weight_nonneg s s) hε.le)
    dsimp only [cost, slack] at h₁ ⊢
    rw [show K.drift v' s = _ from K.drift_lowered v s s ε, if_pos rfl]
    linarith
  have other {i : S} (hi : i ≠ s) (d : D) :
      K.slack c w v' i (K.age d) =
        K.slack c w v i (K.age d) + K.factor i (K.age d) * (K.weight i s * ε) := by
    dsimp only [slack, v']
    rw [K.drift_lowered, if_neg hi]
    ring
  have monotone {i : S} (hi : i ≠ s) (d : D) :
      K.slack c w v i (K.age d) ≤ K.slack c w v' i (K.age d) := by
    rw [other hi]
    exact le_add_of_nonneg_right (mul_nonneg (positiveFactor i d).le
      (mul_nonneg (K.weight_nonneg i s) hε.le))
  refine ⟨v', ?_, ?_, ?_⟩
  · intro i d
    by_cases hi : i = s
    · subst i; exact (same d).le
    · exact (feas i d).trans (monotone hi d)
  · intro i h d
    by_cases hi : i = s
    · subst i; exact same d
    · exact (h d).trans_le (monotone hi d)
  · intro i harc d
    by_cases hi : i = s
    · subst i; exact same d
    · rw [other hi]
      exact add_pos_of_nonneg_of_pos (feas i d) (mul_pos (positiveFactor i d) (mul_pos harc hε))

/-- A strict state can transmit strictness along a backward path, with no
loss of the strict inequalities already obtained. -/
private theorem along_path (c w : ℝ) {i s : S}
    (path : Relation.ReflTransGen (fun k l => 0 < K.weight k l) i s) :
    ∀ v, K.AtEndpoints c w v → K.Strict c w v s →
      ∃ v', K.AtEndpoints c w v' ∧ K.Strict c w v' i ∧
        ∀ j, K.Strict c w v j → K.Strict c w v' j := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro v h h'
    exact ⟨v, h, h', fun _ => id⟩
  | head arc _ ih =>
    intro v h hs
    obtain ⟨v₁, hf₁, hj, keep₁⟩ := ih v h hs
    obtain ⟨v₂, hf₂, keep₂, advance⟩ := K.move_slack c w v₁ _ hf₁ hj
    exact ⟨v₂, hf₂, advance _ arc, fun k hk => keep₂ k (keep₁ k hk)⟩

private theorem tight_at_optimum [Nonempty S] (c w : ℝ) (v : S → ℝ)
    (hw : 0 < w) (hopt : K.Minimizes c w) (hfeas : K.Feasible c w v) (s : S) :
    ∃ d, K.slack c w v s (K.age d) = 0 := by
  classical
  letI : Nonempty D := ⟨K.first⟩
  by_contra! hn
  have hs : K.Strict c w v s := fun d => lt_of_le_of_ne
    (hfeas s _ (K.age_pos d)) (Ne.symm (hn d))
  have allRows (F : Finset S) : ∃ v', K.AtEndpoints c w v' ∧ K.Strict c w v' s ∧
      ∀ k ∈ F, K.Strict c w v' k := by
    induction F using Finset.induction_on with
    | empty => exact ⟨v, fun i d => hfeas i _ (K.age_pos d), hs, by simp⟩
    | @insert k F _ ih =>
      obtain ⟨v₁, hf, hs₁, hF⟩ := ih
      obtain ⟨v₂, hf₂, hk, keep⟩ := K.along_path c w (K.connected k s) v₁ hf hs₁
      refine ⟨v₂, hf₂, keep _ hs₁, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hk
      · exact keep j (hF j h)
  obtain ⟨v', _, _, hstrict⟩ := allRows Finset.univ
  obtain ⟨m, hm, small⟩ := positive_floor
    (fun p : S × D => K.slack c w v' p.1 (K.age p.2) / (K.age p.2 : ℝ))
    (fun p => div_pos (hstrict p.1 (Finset.mem_univ _) p.2)
      (by exact_mod_cast (Nat.zero_lt_of_lt (K.age_pos p.2))))
  let ε := min m w
  have he : 0 < ε := lt_min hm hw
  have hw' : 0 ≤ w - ε := sub_nonneg.mpr (min_le_right _ _)
  have hf' : K.AtEndpoints c (w - ε) v' := by
    intro i d
    have small' := (min_le_left m w).trans (small (i,d))
    have h := (le_div_iff₀ (show 0 < (K.age d : ℝ) by
      exact_mod_cast (Nat.zero_lt_of_lt (K.age_pos d)))).mp small'
    dsimp only [slack, ε, Prod.fst, Prod.snd] at h ⊢
    linarith
  have hle := hopt.2 (show w - ε ∈ {h : ℝ | 0 ≤ h ∧ ∃ v, K.Feasible c h v} from
    ⟨hw', v', K.extend_endpoints c (w - ε) v' hw' hf'⟩)
  linarith

end RestlessMatchings.Planning.ThresholdData

namespace RestlessMatchings.Planning

open scoped BigOperators

theorem local_thresholds : LocalThresholdStatement := by
  intro S D _ _ _ K c w _ hw hmin
  classical
  obtain ⟨v, hfeas⟩ := hmin.1.2
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let u := fun i => v i - v m
  have hshift (i : S) : K.drift u i = K.drift v i := by
    unfold ThresholdData.drift
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [u]
    ring
  have hfeas' : K.Feasible c w u := by
    intro i n hn
    simpa only [ThresholdData.slack, hshift] using hfeas i n hn
  refine ⟨u, fun j => sub_nonneg.mpr (hm j (Finset.mem_univ _)), ⟨m, sub_self _⟩, hfeas', ?_⟩
  intro i
  obtain ⟨d₀, hd₀⟩ := ThresholdData.tight_at_optimum K c w u hw hmin hfeas' i
  have hex : ∃ n : ℕ, ∃ t : D, K.age t = n ∧ K.slack c w u i (K.age t) = 0 :=
    ⟨K.age d₀, d₀, rfl, hd₀⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  refine ⟨t, he, ?_, ?_⟩
  · intro d hd
    rw [ht]
    exact Nat.find_min' hex ⟨d, rfl, hd⟩
  · intro hneg
    by_contra hn
    have ha := K.age_pos t
    have hlt : (1 : ℝ) < K.age t := by exact_mod_cast (show 1 < K.age t by omega)
    have htime := mul_lt_mul_of_pos_right hlt hw
    have hfactor := mul_le_mul_of_nonpos_right (K.factor_mono i (by simp) ha ha) hneg.le
    have hone := hfeas' i 1 (by decide)
    dsimp only [ThresholdData.slack] at hone he
    norm_num at hone
    linarith

#print axioms local_thresholds

end RestlessMatchings.Planning
