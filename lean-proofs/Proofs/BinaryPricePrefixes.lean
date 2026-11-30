import Statements.BinaryPricePrefixes
import Proofs.BinaryDivision
import Mathlib.Data.Nat.ModEq
import Proofs.PriceDecoder

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

theorem decodeProduct {w : ℕ} (a b : Word w) (small : a.value*b.value < 2^w) :
    (a.times b).1.value = a.value*b.value := by
  have h := (Word.binaryArithmetic w a b).2.2.1
  have eq : Nat.ModEq (2^w) (a.value*b.value) (a.times b).1.value :=
    Nat.modEq_iff_dvd.mpr (by exact_mod_cast h)
  exact (eq.eq_of_lt_of_lt small (word_bound _)).symm

theorem decodeAdd {w : ℕ} (a b : Word w) (small : a.value+b.value < 2^w) :
    (a.plus b).1.value = a.value+b.value := by
  have h := (Word.binaryArithmetic w a b).1
  have eq : Nat.ModEq (2^w) (a.value+b.value) (a.plus b).1.value :=
    Nat.modEq_iff_dvd.mpr (by exact_mod_cast h)
  exact (eq.eq_of_lt_of_lt small (word_bound _)).symm

private theorem rebuildSpec {w : ℕ} (q : Word w) (xs : List (PricePair w))
    (room : ∀ p ∈ xs, q.value*p.1.value+p.2.value < 2^w) :
    (rebuildPrefixes q xs).1.map prefixNumbers =
      xs.map (fun p => (q.value*p.1.value+p.2.value,p.1.value)) ∧
    (rebuildPrefixes q xs).2 ≤ 1+xs.length*(2*w+1+w*(20*w+4)+(10*w+1)+4) := by
  induction xs with
  | nil => simp [rebuildPrefixes]
  | cons p xs ih =>
    obtain ⟨s,t⟩ := p
    obtain ⟨vals,bound⟩ := ih (fun p hp => room p (List.mem_cons_of_mem _ hp))
    have head := room (s,t) List.mem_cons_self
    have prod := decodeProduct q s (lt_of_le_of_lt (Nat.le_add_right _ _) head)
    have num := decodeAdd (q.times s).1 t (prod ▸ head)
    have charges := (Word.binaryArithmetic w q s).2.2.2.2.2.1
    have adds := (Word.binaryArithmetic w (q.times s).1 t).2.2.2.1
    simp only [rebuildPrefixes,List.map_cons,List.length_cons,vals,prefixNumbers,num,prod]
    exact ⟨trivial,by rw [Nat.add_mul]; omega⟩

private theorem wordPrefixesSpec {w} (one : Word w) (oneVal : one.value=1)
    (fuel : ℕ) (a b : Word w) (hb : 0 < b.value) (lane : 2*b.value ≤ 2^w)
    (enough : (pricePrefixes a.value b.value).length ≤ fuel) :
    (wordPrefixes one fuel a b).1.map prefixNumbers = pricePrefixes a.value b.value ∧
    (wordPrefixes one fuel a b).2 ≤ 1+fuel*prefixStageCost w fuel := by
  induction fuel generalizing a b with
  | zero =>
    rw [pricePrefixes] at enough
    split at enough <;> simp at enough
  | succ k ih =>
    let out := Word.divModWord b a
    let q := out.1
    let r := out.2.1
    obtain ⟨hq,hr,dc⟩ := Word.binaryDivision w w a b hb lane
    change q.value = _ at hq
    change r.value = _ at hr
    have quotient : (Word.divModWord b a).1.value = a.value/b.value := hq
    have iz := (Word.binaryArithmetic w r r).2.2.2.2.2.2
    by_cases empty : r.value = 0
    · have endbit := iz.1.mpr empty
      have test : (Word.divModWord b a).2.1.isZero.1 = true := endbit
      have last : ¬(0 < b.value ∧ 0 < a.value%b.value) := by omega
      rw [pricePrefixes, dif_neg last]
      simp only [wordPrefixes,test,ite_true,List.map_cons,List.map_nil,prefixNumbers,quotient,oneVal]
      refine ⟨trivial,?_⟩
      change out.2.2 + r.isZero.2 + 3 ≤ _
      rw [iz.2,dc]
      simp only [prefixStageCost,Nat.add_mul,one_mul]; omega
    · have more : 0 < b.value ∧ 0 < a.value%b.value := ⟨hb,by omega⟩
      have rr := Nat.mod_lt a.value hb
      have hstep : pricePrefixes a.value b.value =
          (a.value/b.value,1)::(pricePrefixes b.value r.value).map
            (fun (s,t) => (a.value/b.value*s+t,s)) := by
        rw [pricePrefixes,dif_pos more,hr]
      rw [hstep,List.length_cons,List.length_map] at enough
      obtain ⟨correct,cost⟩ := ih b r (by omega) (by omega) (by omega)
      let ys := (wordPrefixes one k b r).1
      have counts : ys.length = (pricePrefixes b.value r.value).length := by
        simpa [ys] using congrArg List.length correct
      have room (p) (hp : p ∈ ys) : q.value*p.1.value+p.2.value < 2^w := by
        have mem : prefixNumbers p ∈ pricePrefixes b.value r.value := correct ▸ List.mem_map_of_mem hp
        obtain ⟨s,_,t,_⟩ := prefixBounds b.value r.value (by omega) _ mem
        have l := Nat.add_le_add (Nat.mul_le_mul_left q.value s) t
        change q.value*p.1.value+p.2.value ≤ q.value*b.value+r.value at l
        rw [hq,hr,Nat.div_add_mod'] at l
        exact hq ▸ l.trans_lt (word_bound a)
      obtain ⟨rebuild,work⟩ := rebuildSpec q ys room
      have endbit : (r.isZero).1=false := by simpa using mt iz.1.mp empty
      have test : (Word.divModWord b a).2.1.isZero.1 = false := endbit
      rw [hstep]
      simp only [wordPrefixes,test,Bool.false_eq_true,ite_false,List.map_cons,prefixNumbers,oneVal,quotient]
      constructor
      · congr 1
        rw [← correct,List.map_map]
        exact rebuild.trans (by simp [hq,prefixNumbers,Function.comp_def,ys])
      · change out.2.2 + r.isZero.2 + (wordPrefixes one k b r).2 + (rebuildPrefixes q ys).2 + 4 ≤ _
        rw [dc,iz.2]
        rw [counts] at work
        have workLe := work.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show (pricePrefixes b.value r.value).length ≤ k+1 by omega)) 1)
        have mono : prefixStageCost w k ≤ prefixStageCost w (k+1) := by
          simp only [prefixStageCost,Nat.add_mul,one_mul]; omega
        have prior := cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k mono) 1)
        rw [Nat.add_mul,one_mul]
        unfold prefixStageCost at *
        omega

theorem binaryPricePrefixes : BinaryPricePrefixes := by
  intro w one a b h hb hd
  apply wordPrefixesSpec one h _ a b hb hd
  have len := (priceDecoderCorrect a.value b.value 1 hb).1
  have width := Nat.size_le.mpr (word_bound b)
  omega

#print axioms binaryPricePrefixes
end RestlessMatchings.CorrectedPricing
