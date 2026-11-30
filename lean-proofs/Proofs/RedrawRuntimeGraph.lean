import Statements.RedrawRuntimeGraph
import Proofs.RedrawRuntimeRows
import Proofs.RedrawRuntimeKernel

namespace RestlessMatchings.RedrawRuntime.Binary
open scoped BigOperators

theorem graphPreprocessing : GraphPreprocessing := by
  intro E _ s _ ρ p₀ q D S w wf initial history states counts fits enc size lengths hw bytes
  have prep (e i) := empiricalRowRuntime (s e) q (initial e) (history e) i (counts e i)
    (states e) w (lengths e) (hw e i)
  have kernel (e i j) := fittedKernelRuntime (Fin (s e)) (fits e) i j
    (enc e).persistence ((enc e).weights j) wf D (enc e).persistence_eq ((enc e).weights_eq j)
    (enc e).persistence_pos ((enc e).weights_pos j) (bytes e).1 (bytes e).2.1
    ((bytes e).2.2 j).1 ((bytes e).2.2 j).2
  refine ⟨fun e => funext (fun i => funext ((prep e i).2.1)),fun e i j => (kernel e i j).1,?_⟩
  let R := rowBudget S w
  let K := tableBudget wf D
  have row (e i) : (prepareRow (states e) (List.ofFn (counts e i))).cost ≤ R := by
    have hs := size e
    have h := Nat.mul_le_mul hs (show w+s e+3 ≤ w+S+3 by omega)
    have := (prep e i).2.2.1
    dsimp [R,rowBudget]; omega
  have cells (e i) : (∑ j, (tableAt (enc e) D i j).cost) ≤ S*K := by
    calc
      _ ≤ ∑ _ : Fin (s e), K := Finset.sum_le_sum (fun j _ => (kernel e i j).2)
      _ = s e * K := by simp
      _ ≤ S*K := Nat.mul_le_mul_right _ (size e)
  calc
    _ ≤ ∑ e : E, ∑ _ : Fin (s e), (R+S*K) := by
      exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun i _ => Nat.add_le_add (row e i) (cells e i)))
    _ ≤ ∑ _ : E, S*(R+S*K) := Finset.sum_le_sum (fun e _ => by
      simpa using (Nat.mul_le_mul_right (R+S*K) (size e)))
    _ = _ := by simp [Nat.mul_assoc,R,K]

#print axioms graphPreprocessing
end RestlessMatchings.RedrawRuntime.Binary
