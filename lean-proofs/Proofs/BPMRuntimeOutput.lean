import Statements.BPMRuntimeOutput
import Proofs.CostedLPBridge
import Proofs.BPMRuntimeReward

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

private theorem fieldFits {q : ℚ} {width : ℕ} (hw : rationalWidth q ≤ width) :
    (Fraction.ofRat q).Fits width := by
  unfold rationalWidth at hw
  change 0 < q.den ∧ q.num.natAbs ≤ 2^width ∧ q.den ≤ 2^width
  refine ⟨q.den_pos,(Nat.le_pow_clog Nat.one_lt_two q.num.natAbs).trans
    (Nat.pow_le_pow_right (by decide) ?_), (Nat.le_pow_clog Nat.one_lt_two q.den).trans
    (Nat.pow_le_pow_right (by decide) ?_)⟩ <;> omega

private theorem term_le {A : Type} [Fintype A] (f : A → ℕ) (i : A) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

def solvedEdgeOfOutput {s d : ℕ} (K : ThresholdData (Fin (s+1)) (Fin d))
    (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c : ℚ)
    (x : Option (Fin (s+1)) → ℚ) (y : Option (Fin (s+1) × Fin d) → ℚ)
    (age : K.age = m.age) (rewards : ∀ i, K.reward i = (m.reward i : ℝ))
    (factors : ∀ i t, K.factor i (K.age t) = (m.switch i t : ℝ))
    (weights : ∀ i j, K.weight i j = (m.weight i j : ℝ))
    (out : CostedLP.OptimalOutput (CostedLP.priceMatrix m c) (CostedLP.priceRhs m c)
      (CostedLP.minimize none) x y) : SolvedEdge K := by
  have dual := CostedLP.priceOutput m c out
  have feas := dual.1
  have least := dual.2
  have red := (LocalLP.localPriceReduction _ _ K m c age rewards factors weights).2.1
  have optimal : K.Minimizes c (x none : ℝ) :=
    (red _).mpr ⟨⟨_,feas⟩,fun _ ⟨v,hv⟩ => least _ v hv⟩
  let b := outputWidth m c x
  have variableBound (t) : (Fraction.ofRat (x t)).Fits b := by
    apply fieldFits
    have h := term_le (fun a => rationalWidth (x a)) t
    dsimp only [b,outputWidth]; omega
  refine ⟨m,c,x none,fun j => x (some j),b,age,rewards,factors,weights,optimal,feas,?_,
    variableBound none,?_,?_,fun j => variableBound (some j),?_⟩
  · apply fieldFits; dsimp only [b,outputWidth]; omega
  · intro i
    apply fieldFits
    have h := term_le (fun j => rationalWidth (m.reward j)) i
    dsimp only [b,outputWidth]; omega
  · intro i j
    apply fieldFits
    have h := (term_le (fun j => rationalWidth (m.weight i j)) j).trans
      (term_le (fun i => ∑ j, rationalWidth (m.weight i j)) i)
    dsimp only [b,outputWidth]; omega
  · intro i t
    constructor
    · apply fieldFits
      have h := (term_le (fun t => rationalWidth (m.switch i t)) t).trans
        (term_le (fun i => ∑ t, rationalWidth (m.switch i t)) i)
      dsimp only [b,outputWidth]; omega
    · have h := term_le (fun t => Nat.clog 2 (m.age t)) t
      apply (Nat.le_pow_clog Nat.one_lt_two _).trans
      apply Nat.pow_le_pow_right (by decide)
      dsimp only [b,outputWidth]; omega

theorem solverCreatesEdge : SolverCreatesEdge := by
  intro s d K m c x y age rewards factors weights out
  exact ⟨solvedEdgeOfOutput K m c x y age rewards factors weights out,rfl,rfl,rfl,rfl,rfl⟩

#print axioms solverCreatesEdge

end RestlessMatchings.Planning.BPMRuntime
