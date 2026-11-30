import Statements.RedrawRuntimeCalls
import Proofs.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Estimation RedrawFit RedrawRegret Binary
open scoped BigOperators

private theorem cache_spec (n : ℕ) (P : Fin n → Type) (call : (i : Fin n) → Charged (P i)) :
    (∀ i, readCache (cacheCalls n call).result i = (call i).result) ∧
    (cacheCalls n call).cost = 1+n+∑ i, (call i).cost := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,by simp [cacheCalls]⟩
  | succ n ih =>
    obtain ⟨answers,cost⟩ := ih (fun i => P i.succ) (fun i => call i.succ)
    constructor
    · intro i
      exact Fin.cases rfl (fun j => by simpa [readCache,cacheCalls] using answers j) i
    · rw [Fin.sum_univ_succ]
      simp only [cacheCalls,cost]
      omega

theorem fittingCallComposition : FittingCallComposition := by
  intro m n s _ ρ p₀ r hr c T alg counts
  let call := fun (i : Fin m) (j : Fin n) =>
    alg.solve (i,j) (preparedMatrix (s (i,j)).bits (counts (i,j)))
  let row := fun i => cacheCalls n (call i)
  let table := cacheCalls m row
  have outer := cache_spec m _ row
  have inner (i) := cache_spec n _ (call i)
  let fits := fun (e : Edge m n) => readCache (readCache table.result e.1) e.2
  let f := fitFromCounts alg.routines counts
  have hfit : fits = f := by
    funext e
    rcases e with ⟨i,j⟩
    change readCache (readCache (cacheCalls m row).result i) j = (call i j).result
    rw [outer.1 i]
    exact (inner i).1 j
  refine ⟨hfit,?_,?_⟩
  · change HEq (alg.plan fits).result (alg.plan f).result
    rw [hfit]
  · change table.cost+(alg.plan fits).cost+1 = _ + (alg.plan f).cost
    rw [hfit]
    have rc (i) : (row i).cost = 1+n+∑ j, (call i j).cost := (inner i).2
    have ct : table.cost = 1+m+∑ i, (row i).cost := outer.2
    rw [ct]
    simp_rw [rc]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _ = 2+m*(n+2)+(∑ i, ∑ j, (call i j).cost)+(alg.plan f).cost
    simp <;> ring

#print axioms fittingCallComposition
end RestlessMatchings.RedrawRuntime
