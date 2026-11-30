import Statements.BPMGreedy
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.BooleanAlgebra

namespace RestlessMatchings.Planning.BPM

variable {U V E : Type} [DecidableEq U] [DecidableEq V] [DecidableEq E]

private theorem distinct_fresh {X : Type} [DecidableEq X] (f : E → X) (M : Finset E)
    (e : E) (hm : DistinctEndpoints f M) (hf : f e ∉ M.image f) :
    DistinctEndpoints f (insert e M) := by
  intro x hx y hy hxy
  by_cases hxe : x = e
  · subst x
    by_cases hye : y = e
    · exact hye.symm
    · have hy' := (Finset.mem_insert.mp hy).resolve_left hye
      exact False.elim (hf (hxy.symm ▸ Finset.mem_image_of_mem f hy'))
  · have hx' := (Finset.mem_insert.mp hx).resolve_left hxe
    by_cases hye : y = e
    · subst y
      exact False.elim (hf (hxy ▸ Finset.mem_image_of_mem f hx'))
    · exact hm x hx' y ((Finset.mem_insert.mp hy).resolve_left hye) hxy

private theorem scan (left : E → U) (right : E → V) (es : List E) (seed : Finset E)
    (hm : Matching left right seed) :
    let M := greedy left right es seed
    seed ⊆ M ∧ Matching left right M ∧ (∀ e ∈ M, e ∈ seed ∨ e ∈ es) ∧
      ∀ e ∈ es, left e ∈ M.image left ∨ right e ∈ M.image right := by
  induction es generalizing seed with
  | nil => exact ⟨Finset.Subset.refl _, hm, fun _ h => Or.inl h, by simp⟩
  | cons a tail ih =>
    by_cases blocked : left a ∈ seed.image left ∨ right a ∈ seed.image right
    · simp only [greedy, if_pos blocked]
      obtain ⟨hs,hmatch,hfrom,hcov⟩ := ih seed hm
      refine ⟨hs,hmatch,?_,?_⟩
      · intro e he
        exact (hfrom e he).imp id (List.mem_cons_of_mem a)
      · intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact blocked.imp (fun h => Finset.image_subset_image hs h)
            (fun h => Finset.image_subset_image hs h)
        · exact hcov e h
    · simp only [greedy, if_neg blocked]
      have hl : left a ∉ seed.image left := fun h => blocked (Or.inl h)
      have hr : right a ∉ seed.image right := fun h => blocked (Or.inr h)
      obtain ⟨hs,hmatch,hfrom,hcov⟩ := ih (insert a seed)
        ⟨distinct_fresh left seed a hm.1 hl, distinct_fresh right seed a hm.2 hr⟩
      refine ⟨(Finset.subset_insert _ _).trans hs,hmatch,?_,?_⟩
      · intro e he
        rcases hfrom e he with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact Or.inl (Finset.mem_image_of_mem _ (hs (Finset.mem_insert_self _ _)))
        · exact hcov e h

theorem greedy_completion_in_order (left : E → U) (right : E → V) (eligible seed : Finset E)
    (es : List E) (order : ∀ e, e ∈ es ↔ e ∈ eligible)
    (hm : Matching left right seed) (hseed : seed ⊆ eligible) :
    seed ⊆ greedy left right es seed ∧ MaximalMatching left right eligible (greedy left right es seed) := by
  let M := greedy left right es seed
  obtain ⟨hs,hmatch,hfrom,hcov⟩ := scan left right es seed hm
  refine ⟨hs, fun e he => (hfrom e he).elim (fun h => hseed h) (order e).mp,
    hmatch, ?_⟩
  intro e he hn hplus
  rcases hcov e ((order e).mpr he) with hl | hr
  · obtain ⟨f,hf,h⟩ := Finset.mem_image.mp hl
    have heq := hplus.1 f (Finset.mem_insert_of_mem hf) e (Finset.mem_insert_self _ _) h
    exact hn (heq ▸ hf)
  · obtain ⟨f,hf,h⟩ := Finset.mem_image.mp hr
    have heq := hplus.2 f (Finset.mem_insert_of_mem hf) e (Finset.mem_insert_self _ _) h
    exact hn (heq ▸ hf)

theorem greedy_completion : GreedyCompletionStatement := by
  intro U V E _ _ _ left right eligible seed hm hseed
  exact greedy_completion_in_order left right eligible seed eligible.toList (by simp) hm hseed

theorem complete_padding_in_order {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (hcard : Fintype.card U ≤ Fintype.card V)
    (order : List (U × V)) (covers : ∀ e, e ∈ order) (seed : Finset (U × V))
    (hseed : Matching Prod.fst Prod.snd seed) :
    let M := greedy Prod.fst Prod.snd order seed
    seed ⊆ M ∧ Matching Prod.fst Prod.snd M ∧ ∀ u, u ∈ M.image Prod.fst := by
  let M := greedy Prod.fst Prod.snd order seed
  obtain ⟨hs,hm,_,hcov⟩ := scan Prod.fst Prod.snd order seed hseed
  refine ⟨hs, hm, ?_⟩
  intro u
  by_contra! hu
  change u ∉ M.image Prod.fst at hu
  have hx : M.image Prod.fst ≠ Finset.univ := fun h => hu (h.symm ▸ Finset.mem_univ u)
  have leftCard : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn (fun _ ha _ hb h => hm.1 _ ha _ hb h)
  have rightCard : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn (fun _ ha _ hb h => hm.2 _ ha _ hb h)
  have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hx)
  rw [leftCard, Finset.card_univ] at hlt
  have hr : (M.image Prod.snd).card < (Finset.univ : Finset V).card := by
    rw [rightCard, Finset.card_univ]
    exact hlt.trans_le hcard
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hr
  exact (hcov (u,v) (covers _)).elim hu hv

theorem complete_padding : CompletePaddingStatement := by
  intro U V _ _ _ _ hcard seed hseed
  exact complete_padding_in_order hcard (Finset.univ : Finset (U × V)).toList (by simp) seed hseed

/-- On a complete bipartite graph, use the actual greedy construction for
both retained service and real-edge padding. -/
noncomputable def greedySchedule {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {S : U × V → Type} (p : Prices S)
    (hcard : Fintype.card U ≤ Fintype.card V) : Schedule p Prod.fst Prod.snd := by
  let pick := fun z : {z : Labels S // p.Valid Prod.fst Prod.snd z} =>
    greedy Prod.fst Prod.snd (p.eligible z.val).toList (p.good z.val)
  have hpick (z : {z : Labels S // p.Valid Prod.fst Prod.snd z}) :
      p.good z.val ⊆ pick z ∧ MaximalMatching Prod.fst Prod.snd (p.eligible z.val) (pick z) := by
    apply greedy_completion _ _ _ _ z.property.1
    intro e he
    obtain ⟨hw,hd⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, Or.inl hd⟩
  exact {
    choose := pick
    pad := fun z => greedy Prod.fst Prod.snd (Finset.univ : Finset (U × V)).toList (pick z)
    maximal := fun z => (hpick z).2
    serve_good := fun z => (hpick z).1
    pad_contains := fun z => (complete_padding hcard (pick z) (hpick z).2.2.1).1
    pad_matching := fun z => (complete_padding hcard (pick z) (hpick z).2.2.1).2.1 }

#print axioms greedy_completion
#print axioms complete_padding

end RestlessMatchings.Planning.BPM
