import Statements.BPMRuntimeSlack

namespace RestlessMatchings.Planning.BPMRuntime

namespace Word

/-- The carry out of x + (bitwise not y) + 1 decides unsigned y ≤ x. -/
def atLeast {w : ℕ} (x y : Word w) : Bool × ℕ :=
  let (_,carry,cost) := ripple x y.invert true
  (carry,cost+3*w+1)

end Word

/-- Keep the smallest tight age. Empty lists, absent tight endpoints,
and ties have explicit behavior. -/
def leastWord {w : ℕ} : List (Bool × Word w) → Option (Word w) × ℕ
  | [] => (none,1)
  | (flag,age)::xs =>
    let (best,rest) := leastWord xs
    if flag then
      match best with
      | none => (some age,rest+w+3)
      | some y =>
        let (take,cmp) := y.atLeast age
        (some (if take then age else y),rest+cmp+w+3)
    else (best,rest+2)

def thresholdPolicy {w : ℕ} (z localV price excess reward : EncodedFraction w)
    (states : List (WordTerm w)) (endpoints : List (WordEndpoint w)) : Option (Word w) × ℕ :=
  let (drift,c₁) := wordDrift z localV states
  let (flags,c₂) := wordSweep price excess reward drift endpoints
  let (best,c₃) := leastWord (flags.zip (endpoints.map fun t => t.age.num))
  (best,c₁+c₂+c₃+2*endpoints.length+1)

/-- From binary local LP outputs to the least tight age for one state,
with a polynomial number of elementary bit operations. The input
potential can be supplied directly by the LP solver. -/
def BitCostedThresholdPolicy : Prop :=
  ∀ (s d b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c q : ℚ)
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)),
    (Fraction.ofRat c).Fits b → (Fraction.ofRat q).Fits b →
    (Fraction.ofRat (m.reward i)).Fits b →
    (∀ j, (Fraction.ofRat (m.weight i j)).Fits b) →
    (∀ j, (Fraction.ofRat (v j)).Fits b) →
    (∀ t, (Fraction.ofRat (m.switch i t)).Fits b ∧ m.age t ≤ 2^b) →
    let w := (s+1)*(3*b+2)+5*b+4
    ∀ (z localV C Q R : EncodedFraction w) (rows : Fin (s+1) → WordTerm w)
      (endpoints : Fin d → WordEndpoint w),
      z.Encodes (Fraction.ofNat 0) → localV.Encodes (Fraction.ofRat (v i)) →
      C.Encodes (Fraction.ofRat c) → Q.Encodes (Fraction.ofRat q) →
      R.Encodes (Fraction.ofRat (m.reward i)) →
      (∀ j, (rows j).weight.Encodes (Fraction.ofRat (m.weight i j)) ∧
        (rows j).potential.Encodes (Fraction.ofRat (v j))) →
      (∀ t, (endpoints t).age.Encodes (Fraction.ofNat (m.age t)) ∧
        (endpoints t).factor.Encodes (Fraction.ofRat (m.switch i t))) →
      let result := thresholdPolicy z localV C Q R (List.ofFn rows) (List.ofFn endpoints)
      result.1.map Word.value = (thresholdFromDrift m c q (edgeDrift m v i) i).1 ∧
      result.2 ≤ 4+(s+1)*(10*wordPrimitiveBudget w+1)+d*(17*wordPrimitiveBudget w+14*w+9)

end RestlessMatchings.Planning.BPMRuntime
