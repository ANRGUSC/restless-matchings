import Statements.BPMRuntimeLabelAccess
import Proofs.BPMRuntimePolicy
import Proofs.BinaryPricePrefixes

namespace RestlessMatchings.Planning.BPMRuntime

theorem labelAccessCost : LabelAccessCost := by
  intro w one cap h1 hc
  constructor
  · intro states fallback id
    induction states generalizing id with
    | nil => simp [readState,List.getD]; omega
    | cons cell xs ih =>
      obtain ⟨z,zc⟩ := (Word.binaryArithmetic w id one).2.2.2.2.2.2
      by_cases zero : id.value=0
      · simp [readState,z.mpr zero,zero,zc,List.getD,Nat.succ_mul]
        omega
      · have nonzero := Bool.eq_false_iff.mpr (mt z.mp zero)
        let prev := (id.minus one).1
        have pos : one.value ≤ id.value := by omega
        have modEq : Nat.ModEq (2^w) (id.value-one.value) prev.value :=
          Nat.modEq_iff_dvd.mpr (by push_cast [Nat.cast_sub pos]; exact (Word.binaryArithmetic w id one).2.1)
        have iv : id.value=prev.value+1 := by
          have eq := modEq.eq_of_lt_of_lt ((Nat.sub_le ..).trans_lt (word_bound id)) (word_bound _)
          omega
        obtain ⟨out,cost⟩ := ih prev
        simp only [readState,nonzero,Bool.false_eq_true,if_false]
        constructor
        · rw [iv]; exact out
        · have diff := (Word.binaryArithmetic w id one).2.2.2.2.1
          change id.isZero.2+(id.minus one).2+(readState one fallback prev xs).2+2 ≤ _
          simp only [List.length_cons,Nat.succ_mul]
          nlinarith only [zc,diff,cost]
  · intro observed old a hist
    obtain ⟨comp,cc⟩ := word_compare old cap
    cases observed with
    | true => simp [advanceCappedAge,h1,Nat.min_eq_left hc]; omega
    | false =>
      by_cases full : cap.value ≤ old.value
      · have past : cap.value ≤ a := full.trans (hist ▸ Nat.min_le_left ..)
        have yes := comp.trans (decide_eq_true full)
        simp [advanceCappedAge,yes,Nat.min_eq_right (past.trans (Nat.le_succ _))]
        omega
      · have le : a < cap.value := by omega
        have oldEq : old.value=a := hist.trans (Nat.min_eq_left le.le)
        have fit : old.value+one.value < 2^w := by rw [h1,oldEq]; exact (Nat.succ_le_of_lt le).trans_lt (word_bound _)
        have add := CorrectedPricing.decodeAdd old one fit
        have plus := (Word.binaryArithmetic _ old one).2.2.2.1
        have no := comp.trans (decide_eq_false full)
        simp [advanceCappedAge,no,add,oldEq,h1,Nat.min_eq_left (Nat.succ_le_of_lt le)]
        omega

#print axioms labelAccessCost
end RestlessMatchings.Planning.BPMRuntime
