import Statements.RedrawRuntimeCounters
import Proofs.CoverSearch

namespace RestlessMatchings.RedrawRuntime.Binary
open RedrawRegret RedrawFit Estimation

private theorem inc_bits (n : ℕ) : (increment n.bits).1 = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero =>
    change (increment (Nat.bits 0)).1 = (2*0+1).bits
    rw [Nat.bit1_bits]
    simp [increment]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b
    · simp [increment,Nat.bit_val,Nat.bit1_bits]
    · simp only [increment,ih,Nat.bit_val,Bool.toNat_true]
      change false :: (n+1).bits = (2*n+1+1).bits
      rw [show 2*n+1+1=2*(n+1) by omega,Nat.bit0_bits _ (by omega)]

private theorem inc_cost (x : Word) : (increment x).2 ≤ x.length+1 ∧
    (increment x).1.length ≤ x.length+1 := by
  induction x with
  | nil => decide
  | cons h xs ih => cases h <;> simp only [increment,List.length_cons] <;> omega

private theorem eq_word (x y : Word) :
    ((sameWord x y).1=true ↔ x=y) ∧ (sameWord x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [sameWord]
  | cons h xs ih =>
    cases y with
    | nil => simp [sameWord]
    | cons h' ys =>
      by_cases same : h=h'
      · subst h'; have := ih ys
        simp only [sameWord,if_true,List.cons.injEq,true_and,List.length_cons]
        exact ⟨this.1,by omega⟩
      · simp [sameWord,same]

private theorem digits_value (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n hn ih => rw [Nat.bits_append_bit _ _ hn]; simp only [value,ih,Nat.bit_val]; omega

private theorem sameState {s : ℕ} (x i : Fin s) :
    (sameWord x.val.bits i.val.bits).1=true ↔ x=i := by
  rw [(eq_word _ _).1]
  constructor
  · intro h; apply Fin.ext
    simpa only [digits_value] using congrArg value h
  · rintro rfl; rfl

private def record {s : ℕ} (c : Fin s → Fin s → ℕ) (key : Fin s × Fin s) : CounterCell :=
  ⟨key.1.val.bits,key.2.val.bits,(c key.1 key.2).bits⟩

private theorem observe_keys {s : ℕ} (x y : Fin s) (c : Fin s → Fin s → ℕ) (ks : List (Fin s × Fin s))
    (w : ℕ) (width : ∀ i j, (c i j).size ≤ w) :
    let delta := fun i j : Fin s => if x=i ∧ y=j then 1 else 0
    let out := observe x.val.bits y.val.bits (ks.map (record c))
    out.1 = ks.map (record (fun i j => c i j+delta i j)) ∧
    out.2 ≤ 1+ks.length*(4*s+2*w+9) := by
  have len (i : Fin s) : i.val.bits.length ≤ s := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (i.isLt.trans (Nat.lt_two_pow_self))
  induction ks with
  | nil => simp [observe]
  | cons key ks ih =>
    obtain ⟨i,j⟩ := key
    let next := if (sameWord x.val.bits i.val.bits).1 && (sameWord y.val.bits j.val.bits).1 then
       increment (c i j).bits else ((c i j).bits,1)
    have nextval : next.1 = (c i j+(if x=i ∧ y=j then 1 else 0)).bits := by
      by_cases h : x=i ∧ y=j
      · dsimp only [next]
        rw [(sameState _ _).mpr h.1,(sameState _ _).mpr h.2,if_pos h]
        exact inc_bits _
      · have no : ¬ ((sameWord x.val.bits i.val.bits).1 && (sameWord y.val.bits j.val.bits).1)=true := by
          intro both
          have pair : (sameWord x.val.bits i.val.bits).1=true ∧ (sameWord y.val.bits j.val.bits).1=true := by
            simpa using both
          exact h ⟨(sameState _ _).mp pair.1,(sameState _ _).mp pair.2⟩
        dsimp only [next]; rw [if_neg no,if_neg h,Nat.add_zero]
    have wc : (c i j).bits.length ≤ w := by simpa only [Nat.size_eq_bits_len] using width i j
    have small : next.2 ≤ w+1 ∧ next.1.length ≤ w+1 := by
      have := inc_cost (c i j).bits
      dsimp only [next]; split
      · omega
      · change 1 ≤ w+1 ∧ (c i j).bits.length ≤ w+1; omega
    have a := (eq_word x.val.bits i.val.bits).2
    have b := (eq_word y.val.bits j.val.bits).2
    have subtotal : (sameWord x.val.bits i.val.bits).2+(sameWord y.val.bits j.val.bits).2+
        next.2+i.val.bits.length+j.val.bits.length+next.1.length+4 ≤ 4*s+2*w+9 := by
      have := len x; have := len y; have := len i; have := len j; omega
    constructor
    · change ({(record c (i,j)) with tally := next.1} :: _) = _ :: _
      rw [nextval,ih.1]; rfl
    · change (observe x.val.bits y.val.bits (ks.map (record c))).2 +
         (sameWord x.val.bits i.val.bits).2 + (sameWord y.val.bits j.val.bits).2 + next.2+
         i.val.bits.length+j.val.bits.length+next.1.length+4 ≤ 1+(ks.length+1)*(4*s+2*w+9)
      rw [Nat.add_mul,one_mul]; omega

private theorem observe_equals {s : ℕ} (x y : Fin s) (c : Fin s → Fin s → ℕ) :
    (observe x.val.bits y.val.bits (countTable c)).1 =
      countTable (fun i j => c i j+if x=i ∧ y=j then 1 else 0) := by
  let bound := Finset.univ.sup fun i => Finset.univ.sup fun j => (c i j).size
  exact (observe_keys x y c (keys s) bound (fun i j =>
    (Finset.le_sup (f:=fun j => (c i j).size) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup fun j => (c i j).size) (Finset.mem_univ i)))).1

private theorem observed {s : ℕ} (q : ℕ) (c : Fin s → Fin s → ℕ) (x : Fin s) (ys : Steps (Fin s) q) :
    observePath (countTable c) x q ys = countTable (fun i j => c i j+count i j x q ys) := by
  induction q generalizing x c with
  | zero => simp [observePath,count]
  | succ q ih =>
    obtain ⟨y,ys⟩ := ys
    rw [observePath,observe_equals,ih]
    apply congrArg countTable
    funext i j
    by_cases h : x=i <;> by_cases k : y=j <;> simp [count,h,k,Nat.add_assoc]

theorem onlineCountUpdates : OnlineCountUpdates := by
  constructor
  · intro s q x ys
    simpa only [Nat.zero_add] using observed q (fun _ _ => 0) x ys
  · intro s n T hn x y c h
    have le := (coverSearchCorrect n T hn).2.2.1
    let w := 1+Nat.clog 2 (2*T)
    have widths i j : (c i j).size ≤ w :=
      (Nat.size_le_size ((h i j).trans le)).trans (by simp [w,Nat.size_pow,Nat.add_comm])
    have fact := observe_keys x y c (keys s) w widths
    refine ⟨fact.1,?_⟩
    have len : (keys s).length = s^2 := by simp [keys,List.length_flatten,List.map_ofFn,Function.comp_def,pow_two]
    simpa only [countTable,record,len] using fact.2

#print axioms onlineCountUpdates
end RestlessMatchings.RedrawRuntime.Binary
