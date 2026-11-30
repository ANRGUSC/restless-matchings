import Statements.BPMRuntimeStateRows
import Proofs.BPMRuntimeFlags
import Proofs.BPMRuntimeReward

namespace RestlessMatchings.Planning.BPMRuntime

theorem solvedStateRows : SolvedStateRows := by
  classical
  intro s d K x i
  let w := stateWidth s x.bits
  let enc := encodeFraction w
  let rat := fun q => enc (Fraction.ofRat q)
  let one := Word.ofNat w 1
  let half := Word.ofNat w (2^(w-1))
  let states := fun j => (⟨rat (x.model.weight i j),rat (x.potential j)⟩ : WordTerm w)
  let f := stateFlags (enc (Fraction.ofNat 0)) (rat (x.potential i)) (rat x.excess) half (List.ofFn states)
  let v := fun j => (normalizedPotential x.potential j:ℝ)
  have lt : x.bits < w := by dsimp [w,stateWidth]; omega
  have wp : 0<w := by omega
  have ho : one.value=1 := fromNat_exact (by have := Nat.one_lt_two_pow wp.ne'; omega)
  have hh : half.value=2^(w-1) := fromNat_exact (Nat.pow_lt_pow_right (by decide) (by omega))
  have hq : 0 ≤ x.excess := by exact_mod_cast x.optimal.1.1
  have fs := slotFlagCost s d x.bits x.model x.c x.excess x.potential i hq x.cBits x.excessBits
    (x.rewardBits i) (x.weightBits i) x.potentialBits (x.endpointBits i) (enc (Fraction.ofNat 0))
    (rat (x.potential i)) (rat x.excess) half states
    (encodeFraction_spec (Fraction.ofNat_fits 0 x.bits (Nat.zero_le _)) lt)
    (encodeFraction_spec (x.potentialBits i) lt) (encodeFraction_spec x.excessBits lt) hh
    (fun j => ⟨encodeFraction_spec (x.weightBits i j) lt,encodeFraction_spec (x.potentialBits j) lt⟩)
  change f.1 = decide (0<x.excess) ∧ f.2.1 = decide (edgeDrift x.model x.potential i < 0) ∧ f.2.2 ≤ _ at fs
  have realEx : (0 < (x.excess:ℝ)) ↔ 0<x.excess := by exact_mod_cast Iff.rfl
  have drift : (edgeDrift x.model x.potential i:ℝ) = K.drift v i := by
    unfold edgeDrift ThresholdData.drift
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [x.weights]
    dsimp [v,normalizedPotential]; push_cast; ring
  have realDr : (K.drift v i < 0) ↔ edgeDrift x.model x.potential i < 0 := by rw [←drift]; exact_mod_cast Iff.rfl
  have neg : f.2.1 = decide (K.drift v i < 0) := fs.2.1.trans (by
    by_cases nd : K.drift v i<0
    · exact (decide_eq_true (realDr.mp nd)).trans (decide_eq_true nd).symm
    · exact (decide_eq_false (mt realDr.mpr nd)).trans (decide_eq_false nd).symm)
  let ex := extractWord x.bits x.model x.c x.excess x.potential i
  change (let out : StoredState w × ℕ :=
    if f.1 then (⟨f.1,f.2.1,ex.1.getD one⟩,f.2.2+ex.2+w+3) else (⟨false,f.2.1,one⟩,f.2.2+w+3)
    out.1.retained = decide (0<(x.excess:ℝ)) ∧ out.1.negative = decide (K.drift v i < 0) ∧
      out.1.threshold.value = x.time i ∧ out.2 ≤ stateRowBudget s d w)
  by_cases keep : 0<x.excess
  · have yes := fs.1.trans (decide_eq_true keep)
    obtain ⟨_,_,_,extract⟩ := retainedEdgeExtraction s d x.bits K x.model x.c x.excess x.potential
      x.age x.rewards x.factors x.weights keep x.optimal x.feasible x.cBits x.excessBits x.rewardBits
      x.weightBits x.potentialBits x.endpointBits
    obtain ⟨t,_,_,_,_,charge⟩ := extract i
    simp only [yes,if_true]
    have hit : decide (0<(x.excess:ℝ)) = true := decide_eq_true (realEx.mpr keep)
    refine ⟨hit.symm,neg,?_,?_⟩
    · unfold SolvedEdge.time; rw [if_pos keep]
      dsimp only [ex]
      cases q : (extractWord x.bits x.model x.c x.excess x.potential i).1 with
      | none => exact ho
      | some t => rfl
    · have cf := fs.2.2
      change f.2.2 ≤ 5+(s+1)*(10*wordPrimitiveBudget w+1)+2*wordPrimitiveBudget w at cf
      change (extractWord x.bits x.model x.c x.excess x.potential i).2 ≤
        4+(s+1)*(10*wordPrimitiveBudget w+1)+d*(17*wordPrimitiveBudget w+14*w+9) at charge
      dsimp only [stateRowBudget]
      change f.2.2+(extractWord x.bits x.model x.c x.excess x.potential i).2+w+3 ≤ _
      nlinarith only [cf,charge]
  · have no := fs.1.trans (decide_eq_false keep)
    have skip : decide (0<(x.excess:ℝ))=false := decide_eq_false (mt realEx.mp keep)
    simp only [no,Bool.false_eq_true,if_false]
    refine ⟨skip.symm,neg,by simpa [SolvedEdge.time,keep] using ho,?_⟩
    change f.2.2+w+3 ≤ _
    have cf := fs.2.2
    change f.2.2 ≤ 5+(s+1)*(10*wordPrimitiveBudget w+1)+2*wordPrimitiveBudget w at cf
    dsimp only [stateRowBudget]
    nlinarith only [cf,Nat.zero_le (d*(17*wordPrimitiveBudget w+14*w+9)),
      Nat.zero_le ((s+1)*(10*wordPrimitiveBudget w+1))]

#print axioms solvedStateRows
end RestlessMatchings.Planning.BPMRuntime
