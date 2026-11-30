import Statements.BPMRuntimePriceSweep
import Proofs.BinaryPriceUpdate
import Mathlib.Algebra.BigOperators.Fin

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

private theorem cache_spec {w} (xs : List (PricePair w × ℕ)) :
    (cacheEdgeValues xs).1 = xs.map Prod.fst ∧
    (cacheEdgeValues xs).2 = (xs.map Prod.snd).sum+1+xs.length*(2*w+3) := by
  induction xs with
  | nil => simp [cacheEdgeValues]
  | cons a xs ih =>
    cases a
    simp only [cacheEdgeValues,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,ih.1,ih.2]
    exact ⟨True.intro,by ring⟩

theorem incident_spec {w} {A : Type} (flag : A → Bool) (row : A → PricePair w) (xs : List A) :
    (incidentValues (xs.map flag) (xs.map row)).1 = (xs.filter flag).map row ∧
    (incidentValues (xs.map flag) (xs.map row)).2 ≤ 1+xs.length*(2*w+4) := by
  induction xs with
  | nil => simp [incidentValues]
  | cons a xs ih =>
    simp only [List.map_cons,incidentValues,List.length_cons,Nat.add_mul,Nat.one_mul,List.filter_cons]
    cases h : flag a <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,ih.1,Prod.fst,Prod.snd,
      true_and] <;> omega

private theorem vertices_spec {w} {A : Type} (zero one L grid : Word w) (edges : List (PricePair w))
    (row : A → Word w × List Bool) (value : A → ℚ) (budget : ℕ)
    (h : ∀ i, let batch := incidentValues (row i).2 edges
      let run := updatePriceWord zero one L grid (row i).1 batch.1
      (run.1.value:ℚ)/grid.value = value i ∧ batch.2+run.2+w+3 ≤ budget) (xs : List A) :
    let out := updateVertices zero one L grid edges (xs.map row)
    out.1.map (fun q => (q.value:ℚ)/grid.value) = xs.map value ∧ out.2 ≤ 1+xs.length*budget := by
  induction xs with
  | nil => simp [updateVertices]
  | cons i xs ih =>
    obtain ⟨correct,bound⟩ := h i
    obtain ⟨price,flags,hrow⟩ : ∃ a b, row i = (a,b) := ⟨(row i).1,(row i).2,rfl⟩
    simp only [hrow] at correct bound
    simp only [List.map_cons,hrow,updateVertices,List.length_cons,correct,ih.1,true_and]
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem filter_sum {A : Type} (flag : A → Bool) (f : A → ℚ) (xs : List A) :
    ((xs.filter flag).map f).sum = (xs.map fun j => if flag j then f j else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : flag a <;> simp [h,ih]

theorem graphSweepCost : GraphSweepCost := by
  intro n e B w z o L grid p inc run hz ho hl hlb hgrid hgb hp hrow initial budget
  let val := fun j => (run j).1
  let edges := List.ofFn val
  let input := fun i => (p i,List.ofFn (inc i))
  let reference := priceRound L.value grid.value initial budget
  have stored := cache_spec (List.ofFn run)
  simp only [List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn] at stored
  let vertexBound := vertexUpdateBudget w e+1+e*(2*w+4)+w+3
  have per (i : Fin n) :
      let batch := incidentValues (input i).2 edges
      let out := updatePriceWord z o L grid (input i).1 batch.1
      (out.1.value:ℚ)/grid.value = reference[i] ∧ batch.2+out.2+w+3 ≤ vertexBound := by
    let js := List.finRange e
    have read := incident_spec (inc i) val js
    have einf : js.map val = edges := by simp [js,List.finRange,edges,List.map_ofFn,Function.comp_def]
    have iinf : js.map (inc i) = List.ofFn (inc i) := by simp [js,List.finRange,List.map_ofFn,Function.comp_def]
    rw [einf,iinf] at read
    let localEdges := (js.filter (inc i)).map val
    have lbound : localEdges.length ≤ e := by
      simpa [localEdges,js] using List.length_filter_le (inc i) js
    have reps (a : PricePair w) (h : a ∈ localEdges) :
        0 < a.2.value ∧ a.1.value ≤ a.2.value ∧ a.2.value ≤ 2^B := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact hrow j
    have u := binaryPriceUpdate B e z o L grid (p i) localEdges lbound hz ho hl hlb hgrid hgb (hp i) reps
    have bEq : (localEdges.map (prefixValue ∘ prefixNumbers)).sum = budget[i] := by
      dsimp only [localEdges]
      rw [List.map_map,filter_sum]
      simp [budget,js,List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,val]
    change ((updatePriceWord z o L grid (p i) (incidentValues (List.ofFn (inc i)) edges).1).1.value:ℚ) / _ =
      reference[i] ∧ _ ≤ _
    obtain ⟨storedEdges,readCost⟩ := read
    change (incidentValues (List.ofFn (inc i)) edges).1 = localEdges at storedEdges
    dsimp only [input]
    rw [storedEdges]
    refine ⟨?_,?_⟩
    · rw [u.1,bEq]
      simp [reference,priceRound,initial]
    · change _+_+w+3 ≤ vertexBound
      have step : (updatePriceWord z o L grid (p i) localEdges).2 ≤ vertexUpdateBudget w e := u.2
      dsimp only [vertexBound]
      simp only [js,List.length_finRange] at readCost
      omega
  have all := vertices_spec z o L grid edges input (fun i => reference[i]) vertexBound per (List.finRange n)
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at all
  have vals : List.ofFn (fun i : Fin n => reference[i]) = reference.toList := by
    apply List.ext_getElem <;> simp
  dsimp only [graphPriceSweep]
  rw [stored.1,stored.2]
  constructor
  · exact all.1.trans vals
  · have hc := all.2
    dsimp only [input,edges,val,vertexBound] at hc
    linarith only [hc]

#print axioms graphSweepCost

end RestlessMatchings.Planning.BPMRuntime
