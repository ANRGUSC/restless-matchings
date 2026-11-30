import Statements.BPMRuntimeThresholds
import Proofs.LocalPriceLP
import Proofs.Thresholds

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

private theorem minimum_spec (xs : List ℚ) (a : ℚ) :
    xs.foldr min a ∈ a :: xs ∧ xs.foldr min a ≤ a ∧
    ∀ x ∈ xs, xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hm, ha, hx⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨?_, (min_le_right ..).trans ha, ?_⟩
    · rcases le_total x (xs.foldr min a) with h | h
      · simp [min_eq_left h]
      · rw [min_eq_right h]
        simp_all only [List.mem_cons]
        tauto
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact min_le_left ..
      · exact (min_le_right ..).trans (hx y hy)

private def ScanSpec {D : Type} (age : D → ℕ) (tight : D → Bool)
    (ds : List D) : Option ℕ → Prop
  | none => ∀ x ∈ ds, tight x = false
  | some n => (∃ x ∈ ds, tight x = true ∧ age x = n) ∧
    ∀ x ∈ ds, tight x = true → n ≤ age x

private theorem scan_spec {D : Type} (age : D → ℕ) (tight : D → Bool) (ds : List D) :
    ScanSpec age tight ds (scanThresholds age tight ds).1 ∧
      (scanThresholds age tight ds).2 = ds.length := by
  induction ds with
  | nil => simp [scanThresholds, ScanSpec]
  | cons x xs ih =>
    obtain ⟨spec, count⟩ := ih
    cases eqn : scanThresholds age tight xs with
    | mk best k =>
      simp only [eqn, Prod.fst, Prod.snd] at spec count
      subst k
      simp only [scanThresholds, eqn, List.length_cons, Prod.fst, Prod.snd, and_true]
      cases best with
      | none =>
        cases ht : tight x with
        | false =>
          simp only [ht, Bool.false_eq_true, ↓reduceIte, ScanSpec, List.mem_cons]
          rintro y (rfl | hy)
          · exact ht
          · exact spec y hy
        | true =>
          simp only [ht, ↓reduceIte, Option.getD_none, min_self, ScanSpec]
          refine ⟨⟨x, by simp, ht, rfl⟩, ?_⟩
          intro y hy hty
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · simp [spec y hy] at hty
      | some n =>
        obtain ⟨⟨b, hb, htb, hab⟩, lower⟩ := spec
        cases ht : tight x with
        | false =>
          simp only [ht, Bool.false_eq_true, ↓reduceIte, ScanSpec]
          refine ⟨⟨b, List.mem_cons_of_mem _ hb, htb, hab⟩, ?_⟩
          intro y hy hty
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [ht] at hty
          · exact lower y hy hty
        | true =>
          simp only [ht, ↓reduceIte, Option.getD_some, ScanSpec]
          refine ⟨?_, ?_⟩
          · rcases le_total (age x) n with h | h
            · exact ⟨x, by simp, ht, (min_eq_left h).symm⟩
            · exact ⟨b, List.mem_cons_of_mem _ hb, htb, hab.trans (min_eq_right h).symm⟩
          · intro y hy hty
            rcases List.mem_cons.mp hy with rfl | hy
            · exact min_le_left ..
            · exact (min_le_right ..).trans (lower y hy hty)

theorem normalization_spec {s d : ℕ} (K : ThresholdData (Fin (s+1)) (Fin d))
    (v : Fin (s+1) → ℚ) :
    (∀ i, 0 ≤ normalizedPotential v i) ∧ (∃ i, normalizedPotential v i = 0) ∧
    ∀ i, K.drift (fun j => (normalizedPotential v j : ℝ)) i =
      K.drift (fun j => (v j : ℝ)) i := by
  let u := normalizedPotential v
  obtain ⟨mem, _, lower⟩ := minimum_spec (List.ofFn v) (v 0)
  have hm (j) : minimumPotential v ≤ v j := lower _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  obtain ⟨j, hj⟩ : ∃ j, v j = minimumPotential v := by
    rcases List.mem_cons.mp mem with hj | hj
    · exact ⟨0,hj.symm⟩
    · exact List.mem_ofFn.mp hj
  have un (j) : 0 ≤ u j := sub_nonneg.mpr (hm j)
  refine ⟨un, ⟨j, sub_eq_zero.mpr hj⟩, ?_⟩
  intro i
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalizedPotential, Rat.cast_sub]
  ring

theorem extractsThresholds : ExtractsThresholds := by
  intro s d K m c w v age reward factor weight hw optimum feasible
  let u := normalizedPotential v
  obtain ⟨un, uz, vu⟩ := normalization_spec K v
  have feasibility := ((LocalLP.localPriceReduction _ _ K m c age reward factor weight).1
    w (fun j => (v j : ℝ))).mp feasible
  have fu : K.Feasible c w (fun j => (u j : ℝ)) := by
    intro i n hn
    simpa only [ThresholdData.slack, u, vu] using feasibility.2 i n hn
  refine ⟨un, uz, fu, ?_⟩
  intro i
  let f := fun t => decide
    (c + (m.age t : ℚ)*w - m.reward i - m.switch i t * edgeDrift m u i = 0)
  have drift : (edgeDrift m u i : ℝ) = K.drift (fun j => (u j : ℝ)) i := by
    unfold edgeDrift ThresholdData.drift
    rw [show ((∑ j, m.weight i j * (u j - u i) : ℚ) : ℝ) = _ from
      map_sum (Rat.castHom ℝ) _ Finset.univ]
    simp [weight]
  have test (t) : f t = true ↔ K.slack c w (fun j => (u j : ℝ)) i (K.age t) = 0 := by
    simp only [f, decide_eq_true_eq]
    rw [← Rat.cast_inj (α := ℝ)]
    rw [ThresholdData.slack, factor, age]
    simp [reward, drift]
  obtain ⟨t₀, ht₀⟩ := K.tight_at_optimum c w _ (by exact_mod_cast hw) optimum fu i
  obtain ⟨spec, count⟩ := scan_spec m.age f (List.finRange d)
  cases eqn : scanThresholds m.age f (List.finRange d) with
  | mk best k =>
    simp only [eqn, Prod.fst, Prod.snd, List.length_finRange] at spec count
    subst k
    cases best with
    | none =>
      have hfalse := spec t₀ (by simp)
      have htrue := (test t₀).mpr ht₀
      simp [hfalse] at htrue
    | some n =>
      obtain ⟨⟨t, _, ht, hn⟩, least⟩ := spec
      have tight := (test t).mp ht
      refine ⟨t, ?_, tight, ?_, ?_⟩
      · simpa only [thresholdFromDrift, ← hn, age, f] using eqn
      · intro b hb
        simpa only [age, hn] using least b (by simp) ((test b).mpr hb)
      · intro neg
        by_contra diff
        have h := K.age_pos t
        have lt : (1 : ℝ) < K.age t := by exact_mod_cast (show 1 < K.age t by omega)
        have ht' := mul_lt_mul_of_pos_right lt (show 0 < (w : ℝ) by exact_mod_cast hw)
        have hf := mul_le_mul_of_nonpos_right (K.factor_mono i (by simp) h h) neg.le
        have hone := fu i 1 (by decide)
        dsimp only [ThresholdData.slack] at hone tight
        norm_num at hone
        linarith

#print axioms extractsThresholds

end RestlessMatchings.Planning.BPMRuntime
