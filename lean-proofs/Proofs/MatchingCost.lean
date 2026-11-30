import Statements.MatchingCost
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.MatchingCost

theorem equalBits_spec (x y : List Bool) :
    ((equalBits x y).1 = true ↔ x = y) ∧ (equalBits x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [equalBits]
  | cons a xs ih =>
    cases y with
    | nil => simp [equalBits]
    | cons b ys =>
      by_cases h : a = b
      · subst b
        simpa [equalBits] using ih ys
      · simp [equalBits,h]

private theorem test (e : Edge) (seed : List Edge) (w : ℕ)
    (h₁ : e.1.length ≤ w) (h₂ : e.2.length ≤ w) :
    ((occupied e seed).1 = true ↔ ∃ j ∈ seed, e.1=j.1 ∨ e.2=j.2) ∧
    (occupied e seed).2 ≤ 1+(2*w+3)*seed.length := by
  induction seed with
  | nil => simp [occupied]
  | cons j js ih =>
    obtain ⟨leftEq,leftCost⟩ := equalBits_spec e.1 j.1
    obtain ⟨rightEq,rightCost⟩ := equalBits_spec e.2 j.2
    obtain ⟨restEq,restCost⟩ := ih
    have headEq : ((equalBits e.1 j.1).1 || (equalBits e.2 j.2).1) = true ↔
        e.1=j.1 ∨ e.2=j.2 := by simp only [Bool.or_eq_true,leftEq,rightEq]
    have membership : (∃ s ∈ j::js, e.1=s.1 ∨ e.2=s.2) ↔
        (e.1=j.1 ∨ e.2=j.2) ∨ ∃ s ∈ js, e.1=s.1 ∨ e.2=s.2 := by
      constructor
      · rintro ⟨s,hs,h⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl h
        · exact Or.inr ⟨s,hs,h⟩
      · rintro (h | ⟨s,hs,h⟩)
        · exact ⟨j,by simp,h⟩
        · exact ⟨s,List.mem_cons_of_mem _ hs,h⟩
    rw [membership]
    by_cases h : ((equalBits e.1 j.1).1 || (equalBits e.2 j.2).1) = true
    · simp only [occupied,if_pos h,List.length_cons,Nat.mul_succ]
      exact ⟨iff_of_true True.intro (Or.inl (headEq.mp h)),by omega⟩
    · simp only [occupied,if_neg h,List.length_cons,Nat.mul_succ]
      rw [or_iff_right (fun he => h (headEq.mpr he))]
      exact ⟨restEq,by omega⟩

theorem scanCost : ScanCost := by
  intro es
  induction es with
  | nil => intro seed w _; simp [scan,Planning.BPM.greedy]
  | cons e es ih =>
    intro seed w widths
    obtain ⟨h₁,h₂⟩ := widths e (by simp)
    have tail := fun j hj => widths j (List.mem_cons_of_mem e hj)
    obtain ⟨testEq,testBound⟩ := test e seed w h₁ h₂
    have block : (occupied e seed).1 = true ↔
        e.1 ∈ seed.toFinset.image Prod.fst ∨ e.2 ∈ seed.toFinset.image Prod.snd := by
      rw [testEq]
      simp [Finset.mem_image]
      aesop
    cases h : (occupied e seed).1 with
    | true =>
      obtain ⟨same,steps⟩ := ih seed w tail
      simp only [scan,h,if_true,Planning.BPM.greedy,if_pos (block.mp h),same,true_and,
        List.length_cons]
      have mono : es.length * (2 + (2*w+3)*(seed.length+es.length)) ≤
          es.length * (2 + (2*w+3)*(seed.length+(es.length+1))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      rw [Nat.succ_mul]
      nlinarith [Nat.le_mul_of_pos_right (2*w+3) (by omega : 0<es.length+1)]
    | false =>
      obtain ⟨same,steps⟩ := ih (e::seed) w tail
      have hn : ¬ (e.1 ∈ seed.toFinset.image Prod.fst ∨ e.2 ∈ seed.toFinset.image Prod.snd) := by
        intro hb
        have conflict := block.mpr hb
        simp [h] at conflict
      simp only [scan,h,Bool.false_eq_true,if_false,Planning.BPM.greedy,if_neg hn,
        List.toFinset_cons] at same ⊢
      refine ⟨same,?_⟩
      simp only [List.length_cons] at steps ⊢
      have comm : seed.length+1+es.length = seed.length+(es.length+1) := by omega
      rw [comm] at steps
      rw [Nat.succ_mul]
      nlinarith

#print axioms scanCost
end RestlessMatchings.MatchingCost
