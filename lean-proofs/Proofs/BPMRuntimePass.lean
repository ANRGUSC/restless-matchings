import Statements.BPMRuntimePass
import Proofs.BPMRuntimeRound
import Proofs.BinaryPriceResidual

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

theorem resizeWord_correct (W : ℕ) {w : ℕ} (x : Word w) (wide : w ≤ W) :
    (resizeWord W x).1.value = x.value ∧ (resizeWord W x).2 ≤ 3*W+1 := by
  induction W generalizing w with
  | zero =>
    have small : w=0 := by omega
    subst w
    cases x
    decide
  | succ W ih =>
    cases x with
    | nil => simp [resizeWord, Word.zero_value,Word.value]
    | cons b bs =>
      obtain ⟨val,cost⟩ := ih bs (by omega)
      dsimp only [resizeWord,Word.value]
      exact ⟨by rw [val],by omega⟩

private theorem sumRoom (B e k : ℕ) (len : k≤e) :
    (k+1)*(2^B)^k < 2^((e+4)*(B+1)+2) := by
  have power := Nat.pow_le_pow_right (by positivity : 0<2^B) len
  calc
    _ ≤ 2^(e+1)*(2^B)^e := Nat.mul_le_mul (by have h := @Nat.lt_two_pow_self (e+1); omega) power
    _ < _ := by rw [← pow_mul,← pow_add]; apply Nat.pow_lt_pow_right (by decide); nlinarith

private theorem oneResidual {n e B w W} (hw : w=(e+4)*(B+1)+2) (hW : w≤W)
    (z o grid : Word w) (p : Vector (Word w) n) (inc : Fin n → Fin e → Bool)
    (edge : Fin e → PricePair w) (hz : z.value=0) (ho : o.value=1) (hg : 0<grid.value)
    (fits : ∀ j,0<(edge j).2.value ∧ (edge j).1.value≤(edge j).2.value ∧ (edge j).2.value≤2^B)
    (i : Fin n) :
    let result := makeResidualInput W z o grid p[i] (List.ofFn (inc i)) (List.ofFn edge)
    residualValue result.1 = |(p[i].value:ℚ)/grid.value-∑ j, if inc i j then
      prefixValue (prefixNumbers (edge j)) else 0| ∧
    (∀ f ∈ [result.1.1,result.1.2],0<f.2.value ∧ f.1.value≤2^w ∧ f.2.value≤2^w) ∧
    result.2+2 ≤ residualGatherBudget e w W := by
  let js := List.finRange e
  let xs := (js.filter (inc i)).map edge
  let batch := incidentValues (List.ofFn (inc i)) (List.ofFn edge)
  have read := incident_spec (inc i) edge js
  simp only [js,List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at read
  have same : batch.1 = xs := read.1
  have len : xs.length ≤ e := by simpa [xs,js] using List.length_filter_le (inc i) js
  have bound (q) (hq : q ∈ xs) : 0<q.2.value ∧ q.1.value≤q.2.value ∧ q.2.value≤2^B := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq; exact fits j
  have room := sumRoom B e _ len
  rw [← hw] at room
  obtain ⟨dp,_,_,sum,cnt⟩ := sumEdgeWordsCorrect z o hz ho (2^B) Nat.one_le_two_pow xs bound room
  let D := (sumEdgeWords z o xs).1
  have sVal : prefixValue (prefixNumbers D) =
      ∑ j, if inc i j then prefixValue (prefixNumbers (edge j)) else 0 := by
    rw [sum]
    dsimp only [xs]
    rw [List.map_map,filter_sum]
    simp [js,List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have ra := resizeWord_correct W p[i] hW
  have rg := resizeWord_correct W grid hW
  have rn := resizeWord_correct W D.1 hW
  have rd := resizeWord_correct W D.2 hW
  unfold makeResidualInput
  change batch.1 = xs at same
  dsimp only
  rw [show (incidentValues (List.ofFn (inc i)) (List.ofFn edge)).1 = xs from same]
  refine ⟨?_,?_,?_⟩
  · change |((resizeWord W p[i]).1.value:ℚ)/(resizeWord W grid).1.value-
      ((resizeWord W D.1).1.value:ℚ)/(resizeWord W D.2).1.value| = _
    rw [ra.1,rg.1,rn.1,rd.1]
    exact congrArg (fun y => |(p[i].value:ℚ)/grid.value-y|) sVal
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨rg.1 ▸ hg,ra.1 ▸ (word_bound _).le,rg.1 ▸ (word_bound _).le⟩
    · rcases List.mem_singleton.mp hf with rfl
      exact ⟨rd.1 ▸ dp,rn.1 ▸ (word_bound _).le,rd.1 ▸ (word_bound _).le⟩
  · have ec : (sumEdgeWords z o xs).2 ≤ 1+e*(4*wordPrimitiveBudget w+3) :=
      cnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
    have bc : batch.2 ≤ 1+e*(2*w+4) := read.2
    change batch.2 + _ + (resizeWord W p[i]).2 + (resizeWord W grid).2 +
      (resizeWord W D.1).2 + (resizeWord W D.2).2 + 4 + 2 ≤ _
    unfold residualGatherBudget
    linarith only [bc,ec,ra.2,rg.2,rn.2,rd.2]

private theorem gather_spec {A : Type} {w W} (z o grid : Word w) (edges : List (PricePair w))
    (input : A → Word w × List Bool) (bound : ℕ)
    (h : ∀ i, (makeResidualInput W z o grid (input i).1 (input i).2 edges).2+2 ≤ bound)
    (xs : List A) :
    let gathered := gatherResidualInputs W z o grid edges (xs.map input)
    gathered.1 = xs.map (fun i => (makeResidualInput W z o grid (input i).1 (input i).2 edges).1) ∧
    gathered.2 ≤ 1+xs.length*bound := by
  induction xs with
  | nil => simp [gatherResidualInputs]
  | cons a xs ih =>
    obtain ⟨price,flags,hrow⟩ : ∃ p m, input a=(p,m) := ⟨(input a).1,(input a).2,rfl⟩
    have head := h a
    simp only [hrow] at head
    simp only [List.map_cons,hrow,gatherResidualInputs,List.length_cons,ih.1,true_and]
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem listVector {X Y : Type} {n : ℕ} (x : X) (f : X → Y)
    (xs : List X) (v : Vector Y n) (h : xs.map f = v.toList) :
    (Vector.ofFn (fun i : Fin n => xs.getD i.val x)).map f = v := by
  have len : xs.length = n := by simpa using congrArg List.length h
  apply Vector.ext
  intro i hi
  have bound : i < xs.length := len ▸ hi
  have elem := List.getElem_of_eq h (i:=i) (by simpa using bound)
  simpa only [Vector.getElem_map,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound,Option.getD_some,List.getElem_map,Vector.getElem_toList] using elem

set_option maxHeartbeats 900000 in
theorem sharedGraphPassCost : SharedGraphPassCost := by
  intro n e B w W z o L grid rz ro scale tol p inc run hz ho hl hLb hg hgb hp r0 r1 hsc tp tb fits
    price budget out
  let edges := List.ofFn fun j => (run j).1
  let input := fun i : Fin n => (p[i],List.ofFn (inc i))
  let field := fun i => (makeResidualInput W z o grid (input i).1 (input i).2 edges).1
  have wide : w≤W := by dsimp only [W]; nlinarith [Nat.zero_le (n*w)]
  have each (i : Fin n) := oneResidual (w:=w) (W:=W) rfl wide z o grid p inc (fun j => (run j).1)
    hz ho hg fits i
  have gather := gather_spec (W:=W) z o grid edges input (residualGatherBudget e w W)
    (fun i => (each i).2.2) (List.finRange n)
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at gather
  let rs := gatherResidualInputs W z o grid edges (List.ofFn input)
  have gathered : rs.1 = List.ofFn field := gather.1
  have validity (a : ResidualInputs W) (ha : a ∈ rs.1) :
      ∀ f ∈ [a.1,a.2], 0<f.2.value ∧ f.1.value≤2^w ∧ f.2.value≤2^w := by
    rw [gathered] at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (each i).2.1
  have res := binaryPriceResidual w n rz ro scale tol rs.1 (by simp [gathered])
    r0 r1 hsc tp tb validity
  have measure : (rs.1.map residualValue).sum = ∑ i : Fin n, |price[i]-budget[i]| := by
    rw [gathered,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    simpa [price,budget,field,input,edges,Function.comp_def] using (each i).1
  let cached := fun j => ((run j).1,0)
  let update := graphPriceSweep z o L grid (fun i => p[i]) inc cached
  have updateSpec := graphSweepCost n e B z o L grid (fun i => p[i]) inc cached
    hz ho hl hLb hg hgb hp fits
  have next : (Vector.ofFn (fun i : Fin n => update.1.getD i.val z)).map (fun q => (q.value:ℚ)/grid.value) =
      priceRound L.value grid.value price budget := listVector z _ _ _ updateSpec.1
  have updCost := updateSpec.2
  simp only [cached,Finset.sum_const_zero,zero_add] at updCost
  obtain ⟨stop,cost⟩ := res
  rw [measure] at stop
  have table : ((Vector.ofFn run).toList.map Prod.fst) = edges := by simp [edges,Vector.toList_ofFn,List.map_ofFn,Function.comp_def]
  have total : ((Vector.ofFn run).toList.map Prod.snd).sum = ∑ j, (run j).2 := by
    simp [Vector.toList_ofFn,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have fetch : (fun j : Fin e => (((Vector.ofFn run)[j]).1,0)) = cached := by
    funext j; simp [cached]
  dsimp only [out,sharedGraphPass]
  rw [table,total,fetch]
  refine ⟨stop,next,?_⟩
  change (∑ j, (run j).2)+update.2+rs.2+(residualPass rz ro scale tol rs.1).2+_ ≤ _
  have read : rs.2 ≤ 1+n*residualGatherBudget e w W := gather.2
  change (residualPass rz ro scale tol rs.1).2 ≤ wideResidualBudget n W at cost
  change update.2 ≤ 3+e*(2*w+3)+n*(vertexUpdateBudget w e+e*(2*w+4)+w+e+7) at updCost
  unfold sharedPassOverhead
  omega

#print axioms sharedGraphPassCost

end RestlessMatchings.Planning.BPMRuntime
