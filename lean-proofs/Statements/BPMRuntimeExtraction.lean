import Statements.BPMRuntimePolicy

namespace RestlessMatchings.Planning.BPMRuntime

def Word.ofNat : (w n : ℕ) → Word w
  | 0, _ => .nil
  | w+1,n => .cons (decide (n%2=1)) (Word.ofNat w (n/2))

def Word.ofInt (w : ℕ) (z : ℤ) : Word w :=
  if z < 0 then ((Word.zero w).minus (Word.ofNat w z.natAbs)).1 else Word.ofNat w z.natAbs

def encodeFraction (w : ℕ) (x : Fraction) : EncodedFraction w :=
  ⟨Word.ofInt w x.numerator,Word.ofNat w x.denominator⟩

def extractWord {s d : ℕ} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c q : ℚ) (v : Fin (s+1) → ℚ) (i : Fin (s+1)) :=
  let w := (s+1)*(3*b+2)+5*b+4
  let enc := encodeFraction w
  let rat := fun a => enc (Fraction.ofRat a)
  thresholdPolicy (enc (Fraction.ofNat 0)) (rat (v i)) (rat c) (rat q) (rat (m.reward i))
    (List.ofFn fun j => ⟨rat (m.weight i j),rat (v j)⟩)
    (List.ofFn fun t => ⟨enc (Fraction.ofNat (m.age t)),rat (m.switch i t)⟩)

/-- On a positive optimal local LP solution, binary row arithmetic, scanning
and selection produce exactly the paper's least tight threshold. The budget
counts the computation on fixed-width binary input fields. -/
def RetainedEdgeExtraction : Prop :=
  ∀ (s d b : ℕ) (K : ThresholdData (Fin (s+1)) (Fin d))
    (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c q : ℚ) (v : Fin (s+1) → ℚ),
    K.age = m.age → (∀ i, K.reward i = (m.reward i : ℝ)) →
    (∀ i t, K.factor i (K.age t) = (m.switch i t : ℝ)) →
    (∀ i j, K.weight i j = (m.weight i j : ℝ)) →
    0 < q → K.Minimizes c q → LocalLP.LPFeasible m c q (fun i => (v i : ℝ)) →
    (Fraction.ofRat c).Fits b → (Fraction.ofRat q).Fits b →
    (∀ i, (Fraction.ofRat (m.reward i)).Fits b) →
    (∀ i j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ j, (Fraction.ofRat (v j)).Fits b) →
    (∀ i t, (Fraction.ofRat (m.switch i t)).Fits b ∧ m.age t ≤ 2^b) →
    let w := (s+1)*(3*b+2)+5*b+4
    let u := fun j => (normalizedPotential v j : ℝ)
    (∀ j, 0 ≤ u j) ∧ (∃ j, u j = 0) ∧ K.Feasible c q u ∧
      ∀ i, ∃ t : Fin d,
        (extractWord b m c q v i).1.map Word.value = some (K.age t) ∧
        K.slack c q u i (K.age t) = 0 ∧
        (∀ a, K.slack c q u i (K.age a) = 0 → K.age t ≤ K.age a) ∧
        (K.drift u i < 0 → K.age t = 1) ∧
        (extractWord b m c q v i).2 ≤ 4+(s+1)*(10*wordPrimitiveBudget w+1)+
          d*(17*wordPrimitiveBudget w+14*w+9)

end RestlessMatchings.Planning.BPMRuntime
