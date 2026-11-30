import Statements.BinaryGraphDecoder
import Proofs.BinaryPriceDecoder
import Proofs.ExactPriceRun

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

theorem decodeVertices_spec {w : ℕ} {I : Type} (one four grid cap : Word w) (a : I → Word w)
    (p : I → ℚ) (K : ℕ) (per : ∀ i,
      (binaryDecode one four (a i) grid cap).1.map (prefixValue ∘ prefixNumbers) = some (p i) ∧
      (binaryDecode one four (a i) grid cap).2 ≤ K) (indices : List I) :
    let out := decodeVertices one four grid cap (indices.map a)
    out.1.map (Option.map (prefixValue ∘ prefixNumbers)) = indices.map (fun i => some (p i)) ∧
    out.2 ≤ 1+indices.length*(K+2*w+2) := by
  induction indices with
  | nil => simp [decodeVertices]
  | cons i is ih =>
    simp only [List.map_cons,decodeVertices,List.length_cons,Nat.succ_mul]
    refine ⟨by rw [(per i).1,ih.1],?_⟩
    nlinarith only [ih.2,(per i).2]

theorem binaryGraphDecoder : BinaryGraphDecoder := by
  intro n e Δ J B w one four grid cap a M oracle F p h1 h4 hJ hg hs hcap ha hn jp hm hr hc hf hl ev hp hd bal out
  obtain ⟨x,found,near⟩ := priceDistanceAtStop n e Δ J M oracle F p hn jp hm hr hc hf hl ev hp hd bal
  rw [out] at found
  cases Option.some.inj found
  have per (i : Fin n) := binaryPriceDecoder B one four (a i) grid cap h1 h4 (ha i) hs
    (hJ ▸ hcap) hg (p i) (hJ ▸ hd i) (by simpa [hJ] using near i)
  have all := decodeVertices_spec one four grid cap a p _ per (List.finRange n)
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at all
  refine ⟨all.1,all.2.trans_eq ?_⟩
  ring

#print axioms binaryGraphDecoder
end RestlessMatchings.CorrectedPricing
