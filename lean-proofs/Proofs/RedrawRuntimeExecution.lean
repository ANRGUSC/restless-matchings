import Statements.RedrawRuntimeExecution
import Proofs.RedrawRuntimeGraph
import Proofs.RedrawRuntimePolicy
import Proofs.CoverSearch

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Estimation RedrawFit RedrawRegret Binary
open scoped BigOperators

private theorem read_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [value,ih,Nat.bit_val]
    omega

private theorem abs_fraction (x : ℚ) (hx : 0 ≤ x) :
    (x.num.natAbs:ℚ)/x.den = x := by
  have eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have castEq : (x.num.natAbs : ℚ) = (x.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) eq
  rw [castEq,Rat.num_div_den]

private theorem read_rational (x : ℚ) (hx : 0 ≤ x) : (rationalWords x).ratio = x := by
  simpa only [Fraction.ratio,rationalWords,read_bits] using abs_fraction x hx

private def canonicalFit {s : ℕ} {ρ p₀ : ℚ} (fit : Fit (Fin s) ρ p₀) : FitWords fit where
  persistence := rationalWords fit.persistence
  weights j := rationalWords (fit.weights j)
  persistence_eq := read_rational _ (by exact_mod_cast fit.regular.1)
  weights_eq j := read_rational _ (by
    have h : 0 ≤ (fit.weights j : ℝ) := fit.regular.2.2.1 j
    exact_mod_cast h)
  persistence_pos := by simp only [rationalWords,read_bits]; exact fit.persistence.den_pos
  weights_pos j := by simp only [rationalWords,read_bits]; exact (fit.weights j).den_pos

private theorem canonical_widths {E : Type} [Fintype E] {s : E → ℕ} {ρ p₀ : ℚ}
    (fits : (e : E) → Fit (Fin (s e)) ρ p₀) (e : E) :
    let w := outputWidth fits
    let enc := canonicalFit (fits e)
    enc.persistence.numerator.length ≤ w ∧ enc.persistence.denominator.length ≤ w ∧
    ∀ j, (enc.weights j).numerator.length ≤ w ∧ (enc.weights j).denominator.length ≤ w := by
  dsimp only [canonicalFit,rationalWords]
  simp only [Nat.size_eq_bits_len]
  have top : max (rationalWidth (fits e).persistence)
      (Finset.univ.sup fun j => rationalWidth ((fits e).weights j)) ≤ outputWidth fits :=
    Finset.le_sup (f:=fun k => max (rationalWidth (fits k).persistence)
      (Finset.univ.sup fun j => rationalWidth ((fits k).weights j))) (Finset.mem_univ e)
  have persist := (le_max_left _ _).trans top
  refine ⟨(le_max_left _ _).trans persist,(le_max_right _ _).trans persist,?_⟩
  intro j
  have wg : rationalWidth ((fits e).weights j) ≤ outputWidth fits :=
    (Finset.le_sup (f:=fun k => rationalWidth ((fits e).weights k)) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans top)
  exact ⟨(le_max_left _ _).trans wg,(le_max_right _ _).trans wg⟩

private theorem count_le_length {S : Type} [DecidableEq S] (i j x : S) (q : ℕ)
    (ys : Steps S q) : count i j x q ys ≤ q := by
  induction q generalizing x with
  | zero => simp [count]
  | succ q ih =>
    rcases ys with ⟨y,ys⟩
    have sub := ih y ys
    simp only [count]
    split <;> (try split) <;> omega

/-- The empirical matrix physically prepared for the solver agrees with
the statistical empirical matrix, for every possible exploration history. -/
theorem preparedObserved {E : Type} {s : E → ℕ} [∀ e,NeZero (s e)] {q : ℕ}
    (hist : Data (fun e => Fin (s e)) q) (e : E) :
    preparedMatrix (s e).bits (observedCounts hist e) =
      uniformEmpirical (hist e).1 q (hist e).2 := by
  funext i j
  exact (empiricalRowRuntime (s e) q (hist e).1 (hist e).2 i (observedCounts hist e i)
    (s e).bits q.size (read_bits _) (fun k =>
      ⟨read_bits _,by rw [observedCounts,Nat.size_eq_bits_len]
                      exact Nat.size_le_size (count_le_length _ _ _ _ _)⟩)).2.1 j

theorem countToPolicyExecution : CountToPolicyExecution := by
  intro m n _ _ hmn S p₀ ρ hS hp hρ hρ'
  obtain ⟨C,positive,regret⟩ := correctedImplementedReward m n hmn S p₀ ρ hS hp hρ hρ'
  refine ⟨C,positive,?_⟩
  intro s _ size r hr T hT
  try dsimp only
  intro routines
  try dsimp only
  let q := (executableCover n T).1
  let c := (executableCutoff ρ.num.natAbs ρ.den T).1
  let w := 1+Nat.clog 2 (2*T)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have cover := coverSearchCorrect n T hn
  have eqQ : q = cubicCover n T := congrArg Prod.fst cover.1
  have qbits : q.size ≤ w := by
    have hq : q ≤ 2^(Nat.clog 2 (2*T)) := cover.2.2.1
    exact (Nat.size_le_size hq).trans (by simp [w,Nat.size_pow,Nat.add_comm])
  have ratio := abs_fraction ρ hρ
  have hab : ρ.num.natAbs < ρ.den := by
    have h : (ρ.num.natAbs:ℚ)/ρ.den < 1 := ratio.trans_lt hρ'
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ρ.den_pos)).mp h
  have tail := (cutoffAndEmpiricalEncoding.1 ρ.num.natAbs ρ.den T hab hT).2.2.1
  have rratio : (ρ.num.natAbs:ℝ)/ρ.den = (ρ:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun x : ℚ => (x:ℝ)) ratio
  have early : (ρ:ℝ)^c ≤ (T:ℝ)⁻¹ := by simpa only [c,rratio,one_div] using tail
  let actual := fun (h : Data (fun e => Fin (s e)) q) => fitFromCounts routines (observedCounts h)
  have widths (h : Data (fun e => Fin (s e)) q) (e i j) :
      value (observedCounts h e i j) = count i j (h e).1 q (h e).2 ∧
        (observedCounts h e i j).length ≤ w := by
    refine ⟨read_bits _,?_⟩
    rw [observedCounts,Nat.size_eq_bits_len]
    exact (Nat.size_le_size (count_le_length i j (h e).1 q (h e).2)).trans qbits
  have same : actual = routines.fitRows (q:=q) := by
    funext h e
    apply congrArg (routines.fitAt e)
    exact preparedObserved h e
  constructor
  · intro P θ weights reg truth prior v
    change v.value T _/3 - correctedReward hmn P prior r hr T q c actual
      (fun h => routines.schedule (actual h)) ≤ _
    rw [same,eqQ]
    exact regret _ (fun e => by simpa using size e) r hr T hT c early routines P θ weights reg truth prior v
  · intro h
    let fits := actual h
    let enc := fun e => canonicalFit (fits e)
    exact (graphPreprocessing (Edge m n) s ρ p₀ q c S w (outputWidth fits)
      (fun e => (h e).1) (fun e => (h e).2) (fun e => (s e).bits) (observedCounts h) fits enc size
      (fun e => read_bits _) (widths h) (canonical_widths fits)).2.2

#print axioms countToPolicyExecution
end RestlessMatchings.RedrawRuntime
