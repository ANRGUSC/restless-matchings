import Proofs.BinaryGraphDecoder

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

/-- A successful reference decode supplies the distance and denominator
certificate checked by its find operation. This permits substitution of
the binary decoder in an already verified final graph result. -/
theorem stoppedPrices {n e Δ J} {M : Fin n → Fin e → ℚ} {oracle : Fin e → ℚ → ℚ}
    {p : Fin n → ℚ} (good : exactPriceVector M oracle Δ J = some (Vector.ofFn fun i => some (p i))) :
    ∃ x, priceRun M oracle Δ (4*J^2) = some x ∧ ∀ i : Fin n,
      (p i).den ≤ J ∧ |x[i]-p i| ≤ 1/(4*(J:ℚ)^2) := by
  cases found : priceRun M oracle Δ (4*J^2) with
  | none => simp [exactPriceVector,found] at good
  | some x =>
    have pos := priceRunNonnegative found
    simp only [exactPriceVector,found,Option.map_some,Option.some.injEq] at good
    refine ⟨x,rfl,?_⟩
    intro i
    have eq := congrArg (fun out : Vector (Option ℚ) n => out[i.val]) good
    simp only [Vector.getElem_map,Vector.getElem_ofFn] at eq
    unfold decodePrice at eq
    have cert := List.find?_some eq
    simp only [decide_eq_true_eq] at cert
    have rep : (((x[i]).num.toNat:ℚ)/(x[i]).den) = x[i] := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr (pos i)),Rat.num_div_den]
    change (p i).den ≤ J ∧ |((x[i]).num.toNat:ℚ)/(x[i]).den-p i| ≤ 1/(4*(J:ℚ)^2) at cert
    rwa [rep] at cert

theorem decodeReturnedPrices {n e Δ J B} {M : Fin n → Fin e → ℚ} {oracle : Fin e → ℚ → ℚ}
    {p : Fin n → ℚ} (good : exactPriceVector M oracle Δ J = some (Vector.ofFn fun i => some (p i)))
    (one four grid cap : Word (4*B+4)) (a : Fin n → Word (4*B+4))
    (h1 : one.value=1) (h4 : four.value=4) (hg : 0<grid.value) (gb : grid.value ≤ 2^B)
    (hJ : cap.value=J) (jb : J ≤ 2^B) (bits : ∀ i, (a i).value ≤ 2^B)
    (found : priceRun M oracle Δ (4*J^2) = some (Vector.ofFn fun i => ((a i).value:ℚ)/grid.value)) :
    let w := 4*B+4
    let fuel := 2*w+1
    let primitive := 2*w+1+w*(20*w+4)+(13*w+2)
    let out := decodeVertices one four grid cap (List.ofFn a)
    out.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (p i)) ∧
      out.2 ≤ 1+n*(6+2*primitive+fuel*(prefixStageCost w fuel+10*primitive+6)+2*w) := by
  obtain ⟨x,res,close⟩ := stoppedPrices good
  rw [found] at res
  cases Option.some.inj res
  have per (i : Fin n) := binaryPriceDecoder B one four (a i) grid cap h1 h4 (bits i) gb
    (hJ ▸ jb) hg (p i) (hJ ▸ (close i).1) (by simpa [hJ] using (close i).2)
  have all := decodeVertices_spec one four grid cap a p _ per (List.finRange n)
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at all
  exact ⟨all.1,all.2.trans_eq (by ring)⟩

#print axioms decodeReturnedPrices
end RestlessMatchings.CorrectedPricing
