import Statements.PriceDecoder
import Proofs.CorrectedPricing

namespace RestlessMatchings.CorrectedPricing

theorem prefixBounds (a b : ℕ) (hb : 0 < b) :
    ∀ v ∈ pricePrefixes a b, v.1 ≤ a ∧ 0 < v.2 ∧ v.2 ≤ b ∧
      (b ≤ a → 0 < v.1) := by
  rw [pricePrefixes]
  have head : a/b ≤ a ∧ 0 < 1 ∧ 1 ≤ b ∧ (b ≤ a → 0 < a/b) :=
    ⟨Nat.div_le_self .., by decide, hb, fun h => Nat.div_pos h hb⟩
  split
  next h =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact head
    · obtain ⟨⟨s,t⟩,hp,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hs,ht,ht',hpos⟩ := prefixBounds b (a%b) h.2 _ hp
      have hspos := hpos (Nat.mod_lt a hb).le
      have hu := Nat.add_le_add (Nat.mul_le_mul_left (a/b) hs) ht'
      rw [Nat.div_add_mod'] at hu
      exact ⟨hu,hspos,hs,fun _ => Nat.add_pos_right _ ht⟩
  next =>
    simpa using head
termination_by b
decreasing_by exact Nat.mod_lt _ hb

private theorem twiceModLt (b r : ℕ) (hr : 0 < r) (hlt : r < b) : 2*(b%r) < b := by
  have hm := Nat.mod_lt b hr
  have hd : 1 ≤ b/r := Nat.div_pos hlt.le hr
  have hmul := Nat.mul_le_mul_right r hd
  have he := Nat.div_add_mod' b r
  omega

private theorem prefixLength (a b : ℕ) (hb : 0 < b) :
    (pricePrefixes a b).length ≤ 2*b.size+1 := by
  rw [pricePrefixes]
  split
  next h =>
    rw [List.length_cons,List.length_map,pricePrefixes]
    split
    next h' =>
      rw [List.length_cons,List.length_map]
      have shorter := prefixLength (a%b) (b%(a%b)) h'.2
      have small := twiceModLt b (a%b) h.2 (Nat.mod_lt _ hb)
      have p := Nat.lt_size_self b
      have bs := Nat.size_pos.mpr hb
      have step : (b%(a%b)).size ≤ b.size-1 := by
        apply Nat.size_le.mpr
        have eq : b.size = (b.size-1)+1 := by omega
        rw [eq,pow_succ] at p
        omega
      omega
    next => simp; have := Nat.size_pos.mpr hb; omega
  next => simp
termination_by b
decreasing_by
  apply lt_trans (Nat.mod_lt _ (by omega : 0 < a%b)) (Nat.mod_lt _ hb)

theorem convergentMem (a b : ℕ) (hb : 0 < b) (k : ℕ) :
    ((a:ℝ)/b).convergent k ∈ (pricePrefixes a b).map prefixValue := by
  have fl : ⌊(a:ℝ)/b⌋ = (a/b:ℕ) := by
    rw [← Rat.cast_natCast (α:=ℝ) a, ← Rat.cast_natCast (α:=ℝ) b, ← Rat.cast_div,
      Rat.floor_cast, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]
  rw [pricePrefixes]
  split
  next h =>
    let r := a%b
    cases k with
    | zero =>
      rw [Real.convergent_zero,fl,Int.cast_natCast]
      exact List.mem_map.mpr ⟨(a/b,1),List.mem_cons_self,by simp [prefixValue]⟩
    | succ k =>
      rw [Real.convergent_succ,fl,Int.cast_natCast,Int.fract_div_natCast_eq_div_natCast_mod,inv_div]
      obtain ⟨⟨s,t⟩,hm,eq⟩ := List.mem_map.mp (convergentMem b r h.2 k)
      obtain ⟨_,ht,_,hs⟩ := prefixBounds b r h.2 _ hm
      have hs' := hs (Nat.mod_lt _ hb).le
      apply List.mem_map.mpr
      refine ⟨(a/b*s+t,s),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(s,t),hm,rfl⟩),?_⟩
      rw [← eq]
      simp [prefixValue,Nat.cast_add,Nat.cast_mul,add_div,inv_div,
        Nat.ne_of_gt hs']
  next h =>
    have zero : a%b=0 := by omega
    have eq : (a:ℝ)/b = ((a/b:ℕ):ℤ) := by
      apply (div_eq_iff (by positivity)).mpr
      exact_mod_cast (show a=a/b*b from by have := Nat.div_add_mod' a b; omega)
    rw [eq,Real.convergent_of_int,Int.cast_natCast]
    simp [prefixValue]
termination_by b
decreasing_by exact Nat.mod_lt _ hb

theorem priceDecoderCorrect : PriceDecoderCorrect := by
  intro a b J hb
  refine ⟨prefixLength a b hb,fun v hv => ?_,?_⟩
  · obtain ⟨h1,h2,h3,_⟩ := prefixBounds a b hb v hv
    exact ⟨h1,h2,h3⟩
  · intro p hd near
    have liftBound (q : ℚ) (h : |(a:ℚ)/b-q| ≤ 1/(4*(J:ℚ)^2)) :
        |(a:ℝ)/b-q| ≤ 1/(4*(J:ℝ)^2) := by
      have h' := (Rat.cast_le (K:=ℝ)).mpr h
      push_cast at h'
      exact h'
    have realNear := liftBound p near
    obtain ⟨⟨k,eq⟩,uniq⟩ := exactPriceReconstruction J ((a:ℝ)/b) p hd realNear
    have mem := eq ▸ convergentMem a b hb k
    unfold decodePrice
    generalize hl : (pricePrefixes a b).map prefixValue = xs at *
    clear hl
    induction xs with
    | nil => simp at mem
    | cons q xs ih =>
      by_cases test : q.den ≤ J ∧ |(a:ℚ)/b-q| ≤ 1/(4*(J:ℚ)^2)
      · simp only [List.find?,decide_eq_true test]
        exact congrArg some (uniq q test.1 (liftBound q test.2))
      · have ne : p ≠ q := by rintro rfl; exact test ⟨hd,near⟩
        simp only [List.find?,decide_eq_false test]
        exact ih (by simpa [ne] using mem)

#print axioms priceDecoderCorrect
end RestlessMatchings.CorrectedPricing
