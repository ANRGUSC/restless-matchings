import Proofs.DecodeReturnedPrices
import Proofs.BPMRuntimeExtraction
import Proofs.BPMRuntimePass
import Statements.BPMRuntimeLoop

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

private def widenWords {w} (W : ℕ) : List (Word w) → List (Word W) × ℕ
  | [] => ([],1)
  | a::xs =>
    let (b,c) := resizeWord W a
    let (ys,d) := widenWords W xs
    (b::ys,c+d+2)

private theorem widenSpec {w} (W : ℕ) (xs : List (Word w)) (fits : w ≤ W) :
    (widenWords W xs).1 = xs.map (fun x => (resizeWord W x).1) ∧
    (widenWords W xs).2 ≤ 1+xs.length*(3*W+3) := by
  induction xs with
  | nil => simp [widenWords]
  | cons a xs ih =>
    have copy := (resizeWord_correct W a fits).2
    simp only [widenWords,List.map_cons,List.length_cons,ih.1,Nat.succ_mul]
    exact ⟨trivial,by linarith only [copy,ih.2]⟩

/-- Widen the actual stopped graph state into the continued-fraction decoder.
The output is a list of encoded rational pairs, one for each vertex. -/
def decodeGraphWords {n w} (P : ℕ) (J : ℕ) (grid : Word w) (xs : Vector (Word w) n) :=
  let B := w+P
  let W := 4*B+4
  let (d,c₁) := resizeWord W grid
  let (as,c₂) := widenWords W xs.toList
  let (out,c₃) := decodeVertices (Word.ofNat W 1) (Word.ofNat W 4) d (Word.ofNat W J) as
  (out,c₁+c₂+c₃+3*W+4)

def graphDecodeBudget (n w P : ℕ) :=
  let W := 4*(w+P)+4
  let fuel := 2*W+1
  let primitive := 2*W+1+W*(20*W+4)+(13*W+2)
  (3*W+1)+(1+n*(3*W+3))+
    (1+n*(6+2*primitive+fuel*(prefixStageCost W fuel+10*primitive+6)+2*W))+3*W+4

theorem graphWordsAtStop {n e Δ J w P} {M : Fin n → Fin e → ℚ} {oracle : Fin e → ℚ → ℚ}
    {p : Fin n → ℚ} (good : exactPriceVector M oracle Δ J = some (Vector.ofFn fun i => some (p i)))
    (grid : Word w) (xs : Vector (Word w) n) (positive : 0 < grid.value) (precision : J ≤ 2^P)
    (stopped : priceRun M oracle Δ (4*J^2) = some (vertexPrices grid xs)) :
    let out := decodeGraphWords P J grid xs
    out.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (p i)) ∧
      out.2 ≤ graphDecodeBudget n w P := by
  intro out
  let B := w+P
  let W := 4*B+4
  have fits : w ≤ W := by dsimp [W,B]; omega
  have big : (2:ℕ)^w ≤ 2^B := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [B]; omega)
  have cap : J ≤ 2^B := precision.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [B]; omega))
  have strict : (2:ℕ)^B < 2^W := Nat.pow_lt_pow_right Nat.one_lt_two (by dsimp [W]; omega)
  have four : 4 < (2:ℕ)^W := lt_of_lt_of_le (by decide : 4 < 2^4)
    (Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [W]; omega))
  let a := fun i : Fin n => (resizeWord W xs[i]).1
  let d := (resizeWord W grid).1
  have g := resizeWord_correct W grid fits
  have ai (i : Fin n) : (a i).value = xs[i].value := (resizeWord_correct _ _ fits).1
  have unroll : vertexPrices grid xs = Vector.ofFn (fun i => ((a i).value:ℚ)/d.value) := by
    apply Vector.ext
    intro i hi
    simp only [vertexPrices,Vector.getElem_map,Vector.getElem_ofFn,ai,d,g.1]
    rfl
  have res := decodeReturnedPrices (B:=B) good (Word.ofNat W 1) (Word.ofNat W 4) d (Word.ofNat W J) a
    (fromNat_exact ((by decide : 1<4).trans four)) (fromNat_exact four) (g.1 ▸ positive)
    (g.1 ▸ (word_bound grid).le.trans big) (fromNat_exact (cap.trans_lt strict)) cap
    (fun i => (ai i) ▸ (word_bound xs[i]).le.trans big) (stopped.trans (congrArg some unroll))
  obtain ⟨keys,work⟩ := widenSpec W xs.toList fits
  have same : (widenWords W xs.toList).1 = List.ofFn a := by
    rw [keys]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_ofFn,Vector.getElem_toList,a]
      rfl
  have len : xs.toList.length = n := by simp
  rw [len] at work
  dsimp only [out,decodeGraphWords]
  rw [show 4*(w+P)+4 = W from rfl,same]
  refine ⟨res.1,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add g.2 work) res.2) _) _

#print axioms graphWordsAtStop
end RestlessMatchings.CorrectedPricing
