import Statements.RedrawRuntimeFitWords
import Proofs.RedrawRuntimeRows
import Proofs.RedrawRuntimeCover

namespace RestlessMatchings.RedrawRuntime.Binary
open RedrawFit RedrawRegret Estimation

private theorem row_emit (row : PreparedRow) (xs : List Word) (b : ℕ)
    (bound : ∀ x ∈ xs, (row.numerator x).length ≤ b) (den : row.denominator.length ≤ b) :
    (emitRow row xs).1 = xs.map (fun x => (row.numerator x,row.denominator)) ∧
    (emitRow row xs).2 ≤ 1+xs.length*(2*b+3) := by
  induction xs with
  | nil => simp [emitRow]
  | cons x xs ih =>
    have rest := ih (fun y h => bound y (List.mem_cons_of_mem _ h))
    have head := bound x (by simp)
    simp only [emitRow,List.map_cons,rest.1,List.length_cons,Nat.add_mul xs.length 1 _,Nat.one_mul]
    exact ⟨trivial,by omega⟩

theorem empiricalWordMatrix : EmpiricalWordMatrix := by
  intro s n T _ hn q w x ys cs out
  have nlen (n : ℕ) : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact Nat.lt_two_pow_self
  have steps (i j : Fin s) (k : ℕ) (z : Fin s) (tr : Steps (Fin s) k) : count i j z k tr ≤ k := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rcases tr with ⟨next,tail⟩
      have := ih next tail
      simp only [count]; split <;> (try split) <;> omega
  have qbound := (coverSearchCorrect n T hn).2.2.1
  have qsize : q.size ≤ w := (Nat.size_le_size qbound).trans (by simp [w,Nat.size_pow,Nat.add_comm])
  have bits (i j) : value (cs i j) = count i j x q ys ∧ (cs i j).length ≤ w :=
    ⟨bitval _,by dsimp [cs]; rw [Nat.size_eq_bits_len]; exact (Nat.size_le_size (steps i j q x ys)).trans qsize⟩
  let row := fun i => prepareRow s.bits (List.ofFn (cs i))
  have known (i) := empiricalRowRuntime s q x ys i (cs i) s.bits w (bitval s) (bits i)
  let b := w+s+1
  have den (i) : (row i).denominator.length ≤ b := (known i).2.2.2.trans (max_le (by have := nlen s; omega) (by omega))
  have num (i j) : ((row i).numerator (cs i j)).length ≤ b := by
    have size := (bits i j).2
    dsimp only [PreparedRow.numerator,b]
    split <;> (try simp only [List.length_cons,List.length_nil]) <;> omega
  have copy (i) := row_emit (row i) (List.ofFn (cs i)) b (fun z hz => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact num i j) (den i)
  have matrix (is : List (Fin s)) :
      (emitMatrix s.bits (is.map fun i => List.ofFn (cs i))).1 =
        (is.map fun i => List.ofFn (emittedCell cs i)).flatten ∧
      (emitMatrix s.bits (is.map fun i => List.ofFn (cs i))).2 ≤
        1+is.length*(rowBudget s w+(1+s*(2*b+3))+s+2) := by
    induction is with
    | nil => simp [emitMatrix]
    | cons i is ih =>
      have cc : (row i).cost ≤ rowBudget s w := (known i).2.2.1
      have cp := (copy i).2
      rw [List.length_ofFn] at cp
      have eqn := (copy i).1
      simp only [List.map_ofFn,Function.comp_def] at eqn
      change (emitRow (row i) (List.ofFn (cs i))).1 = List.ofFn (emittedCell cs i) at eqn
      simp only [List.map_cons,emitMatrix,List.flatten_cons,List.length_cons,List.length_ofFn,
        Nat.add_mul is.length 1 _,Nat.one_mul,ih.1]
      exact ⟨congrArg (· ++ _) eqn,by change (row i).cost+(emitRow (row i) (List.ofFn (cs i))).2+_+_+_ ≤ _; omega⟩
  have res := matrix (List.finRange s)
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at res
  exact ⟨res.1,res.2,fun i j => ⟨(known i).1,(known i).2.1 j,num i j,den i⟩⟩

#print axioms empiricalWordMatrix
end RestlessMatchings.RedrawRuntime.Binary
