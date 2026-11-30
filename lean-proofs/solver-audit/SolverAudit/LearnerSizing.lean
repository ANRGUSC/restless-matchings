import SolverAudit.FitObserved
import Statements.RedrawRuntimeEnvelope
import SolverAudit.Statements.LearnerSizing

namespace RestlessMatchings.NativeSolver.Binary.LearnerSizing
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime Polynomial

private theorem ceilExact (ρ : ℚ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    reciprocalCeil ρ=⌈(1-(ρ:ℝ))⁻¹⌉₊ := by
  let a := ρ.num.natAbs
  let b := ρ.den
  have bpos : 0 < b := ρ.den_pos
  have num : (a : ℤ)=ρ.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)
  have qa : (a : ℚ)=(ρ.num : ℚ) := by exact_mod_cast num
  have ratio : (a : ℚ)/b=ρ := by rw [qa,Rat.num_div_den]
  have ab : a < b := by
    exact_mod_cast (div_lt_one (by exact_mod_cast bpos : 0 < (b:ℚ))).mp (ratio ▸ h₁)
  have realRatio : (a : ℝ)/b=(ρ : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun r : ℚ => (r:ℝ)) ratio
  have pos : 0 < b-a := by omega
  have gap : ((b-a : ℕ):ℝ)=(b:ℝ)-a := Nat.cast_sub ab.le
  have reciprocal : (1-(ρ:ℝ))⁻¹=(b:ℝ)/((b-a:ℕ):ℝ) := by
    rw [←realRatio,gap,one_sub_div (by exact_mod_cast bpos.ne' : (b:ℝ)≠0),inv_div]
  apply eq_of_forall_ge_iff
  intro k
  rw [reciprocal,Nat.ceil_le,div_le_iff₀ (by exact_mod_cast pos : 0 < ((b-a:ℕ):ℝ))]
  change 1+(b-1)/(b-a) ≤ k ↔ (b:ℝ) ≤ (k:ℝ)*((b-a:ℕ):ℝ)
  have eq : 1+(b-1)/(b-a) ≤ k ↔ b ≤ k*(b-a) := by
    rw [show 1+(b-1)/(b-a) ≤ k ↔ (b-1)/(b-a) < k by omega,Nat.div_lt_iff_lt_mul pos]
    omega
  exact_mod_cast eq

private theorem logWidth (n : ℕ) : n.bits.length-1=n.log2 := by
  rw [Nat.size_eq_bits_len,Nat.log2_eq_log_two]
  by_cases z : n=0
  · simp [z]
  · have hi : n.size ≤ Nat.log 2 n+1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    have lo := Nat.log_lt_of_lt_pow (b:=2) z (Nat.lt_size_self n)
    omega
private theorem clogWidth (t : ℕ) (ht : 0 < t) : (2*t-1).bits.length=Nat.clog 2 (2*t) := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_eq_bits_len,Nat.size_le,Nat.clog_le_iff_le_pow Nat.one_lt_two]
  omega

private theorem appendCopy_spec (a b : List Bool) : appendCopy b a=(a++b,2*a.length+1) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [appendCopy,ih]; omega

theorem expand_spec (xs : List Bool) :
    (expand xs).1=unaryCode (binaryValue xs) ∧ (expand xs).2 ≤ (xs.length+1)*(3*binaryValue xs+6) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    obtain ⟨words,steps⟩ := ih
    have len : (expand xs).1.length=binaryValue xs := by rw [words]; simp [unaryCode]
    constructor
    · cases b <;> simp [expand,appendCopy_spec,words,binaryValue,unaryCode,Nat.two_mul,
        ← List.replicate_add,Nat.one_add,List.replicate_succ]
    · dsimp only [expand]
      rw [appendCopy_spec]
      simp only [Prod.snd,len,List.length_cons,binaryValue]
      nlinarith [Nat.zero_le (xs.length*b.toNat),Nat.zero_le (xs.length*binaryValue xs)]

theorem naturalSize_eq (m n S R T : ℕ) (ρ p₀ : ℚ) (ht : 0 < T) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    naturalSize (datum m n S R T ρ p₀)=learnerInputSize m n S R T ρ p₀ := by
  simp only [naturalSize,datum,scalarLength,scalarDigits,learnerInputSize,logWidth,clogWidth T ht,ceilExact ρ h₀ h₁]

theorem sourceClock (m n S R T : ℕ) (ρ p₀ : ℚ) (ht : 0 < T) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    let x := learnerInputSize m n S R T ρ p₀
    let src := datum m n S R T ρ p₀
    (makeUnary src).1=unaryCode x ∧ (makeUnary src).2 ≤ sizingCost.eval x ∧
      Runs dimensionMachine.program (singletonStore dimensionMachine.input (sourceCode src))
        (singletonStore dimensionMachine.output x.bits) (dimensionMachine.runs src).choose := by
  intro x src
  have correct := naturalSize_eq m n S R T ρ p₀ ht h₀ h₁
  change naturalSize src=x at correct
  have dim : m ≤ x ∧ n ≤ x ∧ S ≤ x ∧ R ≤ x ∧ scalarDigits ρ ≤ x ∧ scalarDigits p₀ ≤ x ∧ Nat.clog 2 (2*T) ≤ x := by
    dsimp only [x,learnerInputSize]; omega
  obtain ⟨mm,nn,ss,rr,bb,pp,tt⟩ := dim
  have bl (n : ℕ) : n.bits.length ≤ n := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have bt : T.bits.length ≤ x+1 := by
    rw [Nat.size_eq_bits_len]
    have tmax := (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
    exact (Nat.size_le_size tmax).trans (by simp [Nat.size_pow]; omega)
  have bound : (sourceCode src).length ≤ 20*(x+1) := by
    have a := bl m; have b := bl n; have c := bl S; have d := bl R
    have e : (ratCode ρ).length ≤ 4*scalarDigits ρ := rationalCode_length ρ
    have f : (ratCode p₀).length ≤ 4*scalarDigits p₀ := rationalCode_length p₀
    simp only [src,datum,sourceCode,dimsCode,cutCode,prodCode,pairBits_length]
    dsimp only [x,learnerInputSize] at *; omega
  obtain ⟨dclk,drun⟩ := (dimensionMachine.runs src).choose_spec
  obtain ⟨out,clk⟩ := expand_spec x.bits
  rw [binaryValue_bits] at out clk
  have mono := dclk.trans (Procedure.eval_nat_mono (p:=dimensionMachine.bound) bound)
  change _ ≤ dimensionMachine.bound.eval (20*(x+1)) at mono
  have u := clk.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (bl x) 1))
  refine ⟨?_,?_,?_⟩
  · simpa only [makeUnary,correct] using out
  · change (dimensionMachine.runs src).choose+(expand (naturalSize src).bits).2 ≤ _
    rw [show (expand (naturalSize src).bits).2=(expand x.bits).2 by rw [correct]]
    simpa only [sizingCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
      Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.add_le_add mono u
  · simpa only [correct] using drun

noncomputable def downstreamCost (p : Polynomial ℕ) : Polynomial ℕ :=
  sizingCost+(evalUnaryPolynomial p).bound

/-- Every fixed layout, precision or slot width can consume the emitted
    unary source size. The second run starts from precisely those cells. -/
theorem sizedPolynomial (p : Polynomial ℕ) (m n S R T : ℕ) (ρ p₀ : ℚ)
    (ht : 0 < T) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    let x := learnerInputSize m n S R T ρ p₀
    let src := datum m n S R T ρ p₀
    let out := makeUnary src
    ∃ ticks, out.2+ticks ≤ (downstreamCost p).eval x ∧
      Runs (evalUnaryPolynomial p).program (singletonStore (evalUnaryPolynomial p).input out.1)
        (singletonStore (evalUnaryPolynomial p).output (unaryCode (p.eval x))) ticks := by
  intro x src out
  obtain ⟨emitted,init,_⟩ := sourceClock m n S R T ρ p₀ ht h₀ h₁
  change out.1=unaryCode x at emitted
  change out.2 ≤ sizingCost.eval x at init
  obtain ⟨t,clk,run⟩ := (evalUnaryPolynomial p).runs x
  rw [emitted]
  refine ⟨t,?_,run⟩
  simpa [downstreamCost,unaryCode] using Nat.add_le_add init clk

theorem sizedList (ps : List (Polynomial ℕ)) (m n S R T : ℕ) (ρ p₀ : ℚ)
    (ht : 0 < T) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    let x := learnerInputSize m n S R T ρ p₀
    let out := makeUnary (datum m n S R T ρ p₀)
    ∃ ticks, out.2+ticks ≤ (sizeListCost ps).eval x ∧
      Runs (evaluateList ps).program (singletonStore (evaluateList ps).input out.1)
        (singletonStore (evaluateList ps).output (listCode unaryCode (ps.map (fun p => p.eval x)))) ticks := by
  intro x out
  obtain ⟨emitted,init,_⟩ := sourceClock m n S R T ρ p₀ ht h₀ h₁
  change out.1=unaryCode x at emitted
  change out.2 ≤ sizingCost.eval x at init
  obtain ⟨t,clk,run⟩ := (evaluateList ps).runs x
  rw [emitted]
  exact ⟨t,by simpa [sizeListCost,unaryCode] using Nat.add_le_add init clk,run⟩

#print axioms sourceClock
#print axioms sizedPolynomial
#print axioms sizedList
end RestlessMatchings.NativeSolver.Binary.LearnerSizing
