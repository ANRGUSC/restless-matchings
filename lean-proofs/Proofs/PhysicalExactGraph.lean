import Proofs.DecodeGraphRun
import Proofs.BPMRuntimeExactPlan
import Proofs.FinalPolicyWidths
import Proofs.InitializedGraphPrice

namespace RestlessMatchings.Planning.BPMRuntime
open BPM CorrectedPricing Matrix
open scoped BigOperators

/-- Empty vertex lists have an empty price table. Otherwise run the decoder
on the word vector that the fixed-point search actually returned. -/
def stoppedTable {n w} (P J : ℕ) (grid : Word w) (out : Option (Vector (Word w) n)) :=
  if n=0 then ([],1) else
    match out with
    | none => ([],1)
    | some xs => decodeGraphWords P J grid xs

set_option maxHeartbeats 1600000 in
theorem physicalExactGraph {u v e w : ℕ} (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (ch : Channels (Fin e) (fun j => Fin (s j+1))) (rep : Represents K ch)
    (data : ∀ j, RationalEndpoints (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c)
    (unit : ∀ j c, priceAnswerValue solve j c ≤ 1)
    (tape : List Bool) (grid : Word w) (positive : 0 < grid.value) (out : Option (Vector (Word w) (u+v)))
    (hn : u+v ≤ tape.length) (he : e ≤ tape.length) (dims : ∀ j, s j ≤ tape.length ∧ d j ≤ tape.length)
    (rr : ∀ j i, (Fraction.ofRat ((data j).model.reward i)).Fits tape.length)
    (ww : ∀ j i k, (Fraction.ofRat ((data j).model.weight i k)).Fits tape.length)
    (ff : ∀ j i t, (Fraction.ofRat ((data j).model.switch i t)).Fits tape.length)
    (aa : ∀ j t, (data j).model.age t ≤ 2^tape.length) :
    let M := graphIncidence left right
    let F := priceAnswerValue solve
    let h := tape.length
    let P := (h+4)^9
    let J := RedrawRuntime.Binary.value (precisionInit tape).1
    out.map (vertexPrices grid) = priceRun (M.map (Int.cast : ℤ → ℚ)) F e (4*J^2) →
    let table := stoppedTable P J grid out
    ∃ p : Fin (u+v) → ℚ,
      table.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (p i)) ∧
      table.2 ≤ graphDecodeBudget (u+v) w P ∧
      graphExactPriceVector M (fun j => (data j).model) solve = some (Vector.ofFn fun i => some (p i)) ∧
      (∀ i, 0 ≤ p i) ∧
      (∀ j, (Fraction.ofRat (p ((left j).castAdd v)+p ((right j).natAdd u))).Fits (2*(h+P)+1)) ∧
      (∀ i, (Fraction.ofRat (p i)).Fits (h+P)) ∧
      residualNorm left right (fun j => (F j (p ((left j).castAdd v)+p ((right j).natAdd u)):ℝ))
        (fun x => (p (x.castAdd v):ℝ)) (fun x => (p (x.natAdd u):ℝ)) = 0 := by
  intro M F h P J run table
  obtain ⟨entries,col⟩ := graph_columns left right
  have init := graphPrecisionInit tape
  have hz : J = 2^P := init.1
  have precision := graphPrecisionCost _ _ h s d (fun j => (data j).model) hn he dims rr ww ff aa
  obtain ⟨p,good,old,pos,bal⟩ := graphPriceWithBound _ _ _ _ K ch data M solve rep entries col
    J (precision.trans init.2.2.1)
  have residual := bipartite_balance left right F p bal
  have each (i : Fin (u+v)) : (Fraction.ofRat (p i)).Fits (h+P) := by
    have nz : u+v ≠ 0 := by have := i.isLt; omega
    have pr := good
    rw [if_neg nz] at pr
    obtain ⟨_,_,near⟩ := stoppedPrices pr
    have cap := (near i).1.trans hz.le
    have range (k j) : 0 ≤ (M k j:ℚ) ∧ (M k j:ℚ) ≤ 1 := by exact_mod_cast entries k j
    have top := vertexUnitBound (fun k j => (M k j:ℚ)) p _ range (fun j => unit j _) bal i
    exact exactVertexFits (pos i) top he cap
  refine ⟨p,?_,?_,old,pos,?_,each,residual⟩
  · by_cases zero : u+v=0
    · have empty : List.ofFn (fun i : Fin (u+v) => some (p i)) = [] :=
        List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using zero)
      simp [table,stoppedTable,zero,empty]
    · rw [if_neg zero] at good
      obtain ⟨x,found,_⟩ := stoppedPrices good
      rw [found] at run
      cases branch : out with
      | none => simp [branch] at run
      | some xs =>
        have eq := Option.some.inj (by simpa only [branch,Option.map_some] using run)
        have decoded := graphWordsAtStop (P:=P) good grid xs positive hz.le
          (found.trans (congrArg some eq.symm))
        simpa only [table,stoppedTable,if_neg zero,branch] using decoded.1
  · by_cases zero : u+v=0
    · simp only [table,stoppedTable,if_pos zero]
      dsimp [graphDecodeBudget]
      omega
    · rw [if_neg zero] at good
      obtain ⟨x,found,_⟩ := stoppedPrices good
      rw [found] at run
      cases branch : out with
      | none => simp [branch] at run
      | some xs =>
        have eq := Option.some.inj (by simpa only [branch,Option.map_some] using run)
        have decoded := graphWordsAtStop (P:=P) good grid xs positive hz.le
          (found.trans (congrArg some eq.symm))
        simpa only [table,stoppedTable,if_neg zero,branch] using decoded.2
  · intro j
    have a := each ((left j).castAdd v)
    have b := each ((right j).natAdd u)
    have v₁ := fraction_canonical_fits (a.add b)
    rw [Fraction.value_add a.1 b.1,Fraction.ofRat_value,Fraction.ofRat_value] at v₁
    convert v₁ using 1 <;> ring

#print axioms physicalExactGraph
end RestlessMatchings.Planning.BPMRuntime
