import Statements.BPMRuntimeLoop
import Proofs.BPMRuntimePass
import Proofs.PriceLoopCost

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing
open scoped BigOperators

private theorem nextInBox {n w : ℕ} (e : ℕ) (grid L : Word w) (p next : Vector (Word w) n)
    (b : Vector ℚ n) (dg : 0<grid.value) (ll : 0<L.value)
    (hp : ∀ i : Fin n, p[i].value ≤ e*grid.value)
    (hb : ∀ i : Fin n, b[i] ≤ e)
    (hn : vertexPrices grid next = priceRound L.value grid.value (vertexPrices grid p) b) :
    ∀ i : Fin n, next[i].value ≤ e*grid.value := by
  intro i
  let x : ℚ := (p[i].value:ℚ)/grid.value
  have d : (0:ℚ)<grid.value := by exact_mod_cast dg
  have l : (0:ℚ)<L.value := by exact_mod_cast ll
  have l₁ : (1:ℚ)≤L.value := by exact_mod_cast ll
  have hx : x ≤ e := (div_le_iff₀ d).mpr (by exact_mod_cast hp i)
  have blend : x-(x-b[i])/L.value ≤ e := by
    rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ l]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr l₁),hb i]
  have peak : max (x-(x-b[i])/L.value) 0 ≤ e := max_le blend (by positivity)
  have tilt := mul_le_mul_of_nonneg_right peak d.le
  have rounded : ⌊max (x-(x-b[i])/L.value) 0*grid.value⌋₊ ≤ e*grid.value := by
    have cast : ((e*grid.value:ℕ):ℚ) = e*(grid.value:ℚ) := by push_cast; rfl
    rw [← cast] at tilt
    simpa only [Nat.floor_natCast] using Nat.floor_mono tilt
  have value := congrArg (fun y : Vector ℚ n => y[i]) hn
  simp [vertexPrices,priceRound] at value
  change (next[i].value:ℚ)/grid.value = (⌊max (x-(x-b[i])/L.value) 0*grid.value⌋₊:ℚ)/grid.value at value
  have same : next[i].value = ⌊max (x-(x-b[i])/L.value) 0*grid.value⌋₊ := by
    exact_mod_cast (div_left_inj' d.ne').mp value
  simpa only [same] using rounded

set_option maxHeartbeats 1200000 in
theorem bipartitePriceLoopDegree : BipartitePriceLoopDegree := by
  intro u v e Δ t U B K ht n ℓ den fuel width w W z o L grid rz ro H tol left right mask
    solve scalar inc rows hz ho hL hgrid hrz hro hH htol tpos Lroom droom proom troom spec pass out
  let M := (graphIncidence left right).map (Int.cast : ℤ → ℚ)
  let valid := fun p : Vector (Word w) n => ∀ i : Fin n, p[i].value ≤ Δ*grid.value
  have gridPos : 0<grid.value := by rw [hgrid]; exact Nat.two_pow_pos _
  have lpos : 0<L.value := by rw [hL]; dsimp only [ℓ]; omega
  have hcap : Δ*grid.value ≤ 2^B := hgrid ▸ proom
  have per (p) (live : valid p) :
      let price := vertexPrices grid p
      let budget := priceBudgets M scalar price
      (pass p).1 = decide ((∑ i : Fin n, |price[i]-budget[i]|) ≤ 1/(t:ℚ)) ∧
      vertexPrices grid (pass p).2.1 = priceRound ℓ den price budget ∧
      valid (pass p).2.1 ∧ (pass p).2.2 ≤ bipartitePassBudget n e w W K := by
    intro price budget
    let a := fun j => p[(left j).castAdd v]
    let b := fun j => p[(right j).natAdd u]
    let call := fun j => wordEdgeQuery grid (a j) (b j) (solve j)
    let word := fun j => ((a j).plus (b j)).1
    have small (i : Fin n) : p[i].value≤2^B := (live i).trans hcap
    have added (j) : (word j).value = (a j).value+(b j).value := by
      apply decodeAdd
      have hpow : (2:ℕ)^(B+1) < 2^w := Nat.pow_lt_pow_right (by decide) (by
        dsimp only [w]; nlinarith [Nat.zero_le (e*(B+1))])
      rw [pow_succ] at hpow
      dsimp only [a,b]
      have := small ((left j).castAdd v)
      have := small ((right j).natAdd u)
      omega
    have answer (j) := spec j (word j) (by
      rw [added,← hgrid]
      have a₁ := live ((left j).castAdd v)
      have b₁ := live ((right j).natAdd u)
      dsimp only [a,b]; omega)
    have fits (j) : let f := (call j).1
        0<f.2.value ∧ f.1.value≤f.2.value ∧ f.2.value≤2^B :=
      ⟨(answer j).1,(answer j).2.1,(answer j).2.2.1⟩
    have fee (j) : (call j).2 ≤ K+10*w+4 := by
      have cost := (answer j).2.2.2.2
      have add := (Word.binaryArithmetic w (a j) (b j)).2.2.2.1
      change (solve j (word j,grid)).2+((a j).plus (b j)).2+3 ≤ _
      omega
    let raw := Vector.ofFn fun i : Fin n => ∑ j, if mask i j then prefixValue (prefixNumbers (call j).1) else 0
    have actual (j) : scalar j (∑ i, M i j*price[i]) = prefixValue (prefixNumbers (call j).1) := by
      have q : (∑ i, M i j*price[i]) = ((word j).value:ℚ)/grid.value := by
        rw [Fin.sum_univ_add,added]
        simp [M,graphIncidence,price,vertexPrices,ite_mul,a,b,add_div]
      rw [q]
      exact (answer j).2.2.2.1.symm
    have budgetEq : raw = budget := by
      apply Vector.ext
      intro i hi
      dsimp only [n] at hi
      simp [budget,priceBudgets,raw,n]
      apply Finset.sum_congr rfl
      intro j _
      have m := inc ⟨i,hi⟩ j
      change M ⟨i,hi⟩ j = _ at m
      rw [m]
      cases flag : mask ⟨i,hi⟩ j with
      | false => simp [flag]
      | true => simpa [flag] using (actual j).symm
    have budgetBound (i : Fin n) : budget[i] ≤ Δ := by
      rw [← budgetEq]
      simp [raw,n]
      have point (j : Fin e) : (if mask i j then prefixValue (prefixNumbers (call j).1) else 0) ≤
          (if mask i j then (1:ℚ) else 0) := by
        split <;> simp_all only [Bool.false_eq_true,↓reduceIte]
        · exact (div_le_one (by exact_mod_cast (fits j).1)).mpr (by exact_mod_cast (fits j).2.1)
        · exact le_rfl
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => point j)).trans (rows i)
    have eqPrice : (Vector.ofFn fun i : Fin n => (p[i].value:ℚ)/grid.value) = price := by
      ext i hi
      simp [price,vertexPrices]
    obtain ⟨stop,step,work⟩ := sharedGraphPassCost n e B z o L grid rz ro H tol p mask call
      hz ho lpos (hL ▸ Lroom) gridPos (hgrid ▸ droom) small hrz hro hH (htol ▸ tpos) (htol ▸ troom) fits
    change _ = decide ((∑ i : Fin n, |_-raw[i]|) ≤ 1/(tol.value:ℚ)) at stop
    change _ = priceRound _ _ _ raw at step
    rw [eqPrice,budgetEq,htol] at stop
    rw [eqPrice,budgetEq] at step
    have link : vertexPrices grid (pass p).2.1 = priceRound L.value grid.value price budget := step
    refine ⟨stop,hL ▸ hgrid ▸ link, nextInBox Δ grid L p _ budget gridPos lpos live budgetBound link,?_⟩
    apply work.trans
    unfold bipartitePassBudget
    gcongr
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => fee j)
  have run := (priceLoopCost n e Δ t U ht).2.2.2 _ (vertexPrices grid) valid pass
    (bipartitePassBudget n e w W K) M scalar per (Vector.replicate n z)
    (fun i => by simp [hz]) (by ext i hi; simp [vertexPrices,hz])
  exact run

theorem bipartitePriceLoop : BipartitePriceLoop := by
  intro u v e t U B K ht n ℓ den fuel width w W z o L grid rz ro H tol left right mask
    solve scalar inc
  have cap (i : Fin n) : (∑ j, if mask i j then (1:ℚ) else 0) ≤ e := by
    have bound (j : Fin e) : (if mask i j then (1:ℚ) else 0) ≤ 1 := by split <;> norm_num
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
  exact bipartitePriceLoopDegree u v e e t U B K ht z o L grid rz ro H tol left right mask solve scalar inc cap

#print axioms bipartitePriceLoopDegree
#print axioms bipartitePriceLoop
end RestlessMatchings.Planning.BPMRuntime
