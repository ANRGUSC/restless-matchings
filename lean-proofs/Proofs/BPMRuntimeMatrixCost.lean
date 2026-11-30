import Statements.BPMRuntimeMatrixCost
import Proofs.BPMRuntimeMatrix
import Proofs.BPMRuntimeExtraction

namespace RestlessMatchings.Planning.BPMRuntime

private theorem field_sum_spec {w : ℕ} {A : Type} {zero : EncodedFraction w}
    (hz : zero.Encodes (Fraction.ofNat 0)) (word : A → EncodedFraction w) (raw : A → Fraction)
    (h : ∀ j, (word j).Encodes (raw j)) (xs : List A) :
    (wordFieldSum zero (xs.map word)).1.Encodes (accumulate (xs.map raw)) ∧
    (wordFieldSum zero (xs.map word)).2 ≤ 1+xs.length*(4*wordPrimitiveBudget w+2) := by
  induction xs with
  | nil => exact ⟨hz,by simp [wordFieldSum]⟩
  | cons a xs ih =>
    obtain ⟨plus,c⟩ := combine_spec false (h a) ih.1
    refine ⟨plus,?_⟩
    dsimp only [List.map_cons,wordFieldSum,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add ih.2 c) 2).trans_eq (by ring)

theorem localMatrixBitCost : LocalMatrixBitCost := by
  intro s d b m c hc hr hw hf ha row col
  obtain ⟨value,rawFits,canon⟩ := localMatrixEncoding s d b m c hc hr hw hf ha row col
  refine ⟨value,rawFits,canon,?_⟩
  let w := matrixFieldWidth s b+2
  have room : b<w := by dsimp [w,matrixFieldWidth]; omega
  let zero := encodeFraction w (Fraction.ofNat 0)
  have hz : zero.Encodes (Fraction.ofNat 0) := encodeFraction_spec (Fraction.ofNat_fits 0 b (Nat.zero_le _)) room
  have base : 1 ≤ matrixEntryBudget s w := by dsimp [matrixEntryBudget]; omega
  have four : 4*wordPrimitiveBudget w ≤ matrixEntryBudget s w := by
    unfold matrixEntryBudget; omega
  cases row with
  | none =>
    cases col with
    | price => exact ⟨encodeFraction_spec rawFits (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega)),base⟩
    | state j => exact ⟨hz,base⟩
    | rhs => exact ⟨hz,base⟩
  | some q =>
    obtain ⟨i,t⟩ := q
    cases col with
    | price =>
      have a := encodeFraction_spec (Fraction.ofNat_fits _ _ (ha t)) room
      obtain ⟨v,k⟩ := combine_spec true hz a
      refine ⟨?_,?_⟩
      · simpa only [matrixWord,integerEntry,zero,Fraction.sub,Fraction.ofNat,Int.cast_ofNat_Int,
          Nat.cast_one,mul_one,zero_mul,zero_sub,↓reduceIte] using v
      · exact k.trans four
    | rhs =>
      obtain ⟨v,k⟩ := combine_spec true (encodeFraction_spec hc room) (encodeFraction_spec (hr i) room)
      exact ⟨v,k.trans four⟩
    | state j =>
      let enc := fun k => encodeFraction w (Fraction.ofRat (m.weight i k))
      let raw := fun k => Fraction.ofRat (m.weight i k)
      have sum := field_sum_spec hz enc raw (fun k => encodeFraction_spec (hw i k) room) (List.finRange (s+1))
      simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at sum
      let total := if j=i then wordFieldSum zero (List.ofFn enc) else (zero,1)
      let rawTotal := if j=i then accumulate (List.ofFn raw) else Fraction.ofNat 0
      have chosen : total.1.Encodes rawTotal ∧ total.2 ≤ 1+(s+1)*(4*wordPrimitiveBudget w+2) := by
        by_cases eq : j=i
        · simpa only [total,rawTotal,if_pos eq] using sum
        · simp only [total,rawTotal,if_neg eq,Prod.fst,Prod.snd]; exact ⟨hz,by omega⟩
      obtain ⟨diff,bd⟩ := combine_spec true (encodeFraction_spec (hw i j) room) chosen.1
      obtain ⟨prod,bp⟩ := product_spec (encodeFraction_spec (hf i t) room) diff
      refine ⟨prod,?_⟩
      change total.2 + _ + _ + 2 ≤ matrixEntryBudget s w
      apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add chosen.2 bd) bp) 2).trans
      dsimp only [matrixEntryBudget]
      omega

#print axioms localMatrixBitCost

end RestlessMatchings.Planning.BPMRuntime
