import Statements.GraphPrecisionInit

namespace RestlessMatchings.Planning.BPMRuntime
open RedrawRuntime.Binary

private theorem copy_spec (block tail : List Bool) :
    copyZeros block tail = (List.replicate block.length false ++ tail,2*block.length+1) := by
  induction block with
  | nil => simp [copyZeros]
  | cons x xs ih => simp [copyZeros,ih,List.replicate_succ]; omega

theorem repeat_spec (b slots : List Bool) :
    repeatBlock b slots = (List.replicate (slots.length*b.length) false,1+slots.length*(2*b.length+3)) := by
  induction slots with
  | nil => simp [repeatBlock]
  | cons x xs ih =>
    simp [repeatBlock,ih,copy_spec,← List.replicate_add,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    omega

private theorem build_spec (slots : List Bool) (m : ℕ) (eq : slots.length=m) (hm : 4 ≤ m) (k : ℕ) :
    (precisionZeros slots k).1 = List.replicate (m^k) false ∧
    (precisionZeros slots k).2 ≤ (7*k+2)*m^k := by
  induction k with
  | zero => simp [precisionZeros]
  | succ k ih =>
    simp only [precisionZeros,repeat_spec,ih.1,List.length_replicate,eq]
    constructor
    · rw [pow_succ,Nat.mul_comm m]
    · have a := Nat.one_le_pow k m (by omega)
      have b := Nat.mul_le_mul_left (m^k) hm
      have grow := Nat.le_mul_of_pos_right ((7*k+2)*m^k) (by omega : 0<m)
      have mul := Nat.mul_le_mul_left m a
      rw [pow_succ]
      nlinarith only [a,b,grow,mul,ih.2]

private theorem zeroValue (n : ℕ) (tl : List Bool) :
    value (List.replicate n false ++ tl) = 2^n*value tl := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,value,ih,pow_succ]; ring

theorem graphPrecisionInit : GraphPrecisionInit := by
  intro tape h b
  let slots := false::false::false::false::tape
  have spec := build_spec slots (h+4) (by rfl) (by omega) 9
  dsimp only [precisionInit]
  rw [show false::false::false::false::tape = slots from rfl]
  have layout := spec.1
  change (precisionZeros slots 9).1 = List.replicate b false at layout
  simp only [layout,copy_spec,List.length_replicate,zeroValue,value,Bool.toNat_true,Bool.toNat_false,
    Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,one_mul]
  have size : uniformPriceBits h ≤ b := by
    dsimp [uniformPriceBits,matrixFieldWidth,b]
    ring_nf
    omega
  have charged := spec.2
  change (precisionZeros slots 9).2 ≤ (7*9+2)*b at charged
  refine ⟨True.intro,?_,Nat.pow_le_pow_right Nat.zero_lt_two size,?_⟩
  · generalize (2:ℕ)^b = z
    ring
  · omega

#print axioms graphPrecisionInit

theorem precisionTapeLengths (tape : List Bool) :
    let P := (tape.length+4)^9
    (precisionInit tape).1.length = P+1 ∧ (precisionInit tape).2.1.length = 2*P+3 := by
  intro P
  let slots := false::false::false::false::tape
  have block := (build_spec slots (tape.length+4) (by rfl) (by omega) 9).1
  change (precisionZeros slots 9).1 = List.replicate P false at block
  dsimp only [precisionInit]
  rw [show false::false::false::false::tape = slots from rfl,block]
  simp [copy_spec,List.length_replicate] <;> omega

end RestlessMatchings.Planning.BPMRuntime
