import Statements.RedrawRuntimePhaseBounds
import Proofs.RedrawRuntimeFitWords
import Proofs.RedrawRuntimeEnvelope
import Proofs.RedrawRuntimeBits
import Proofs.RedrawRuntimeCover

namespace RestlessMatchings.RedrawRuntime
open MainRegret RedrawFit RedrawRegret Estimation Polynomial

private theorem copy_mono {s w S W : ℕ} (hs : s ≤ S) (hw : w ≤ W) :
    Binary.empiricalCopyBudget s w ≤ Binary.empiricalCopyBudget S W := by
  dsimp only [Binary.empiricalCopyBudget,Binary.rowBudget]
  gcongr

theorem learnerPhaseBounds : LearnerPhaseBounds := by
  intro run spec m n S R T ρ p₀ hn h0 h1 ht x cover q D
  let w := 1+Nat.clog 2 (2*T)
  have dim : m ≤ x ∧ n ≤ x ∧ S ≤ x ∧ scalarDigits ρ ≤ x ∧ ⌈(1-(ρ:ℝ))⁻¹⌉₊ ≤ x ∧ Nat.clog 2 (2*T) ≤ x := by
    dsimp only [x,learnerInputSize]; omega
  obtain ⟨hm,hN,hS,hR,hΛ,hL⟩ := dim
  have lo : ρ.num.natAbs < ρ.den := by
    have eq := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h0)
    have cast : (ρ.num.natAbs:ℚ)=(ρ.num:ℚ) := by simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℚ)) eq
    have rat : (ρ.num.natAbs:ℚ)/ρ.den=ρ := by rw [cast,Rat.num_div_den]
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ρ.den_pos)).mp (rat.trans_lt h1)
  have proper := (show Binary.value ρ.num.natAbs.bits < Binary.value ρ.den.bits by simpa only [Binary.bitval] using lo)
  have live := (show 0 < Binary.value T.bits by simpa only [Binary.bitval] using ht)
  obtain ⟨cc,_,_,_,_,cost⟩ := spec _ _ _ proper live
  simp only [Binary.bitval] at cc
  obtain ⟨cov,cb⟩ := Binary.explorationDigitRuntime n T hn ht
  refine ⟨proper,live,cov.trans (congrArg Prod.fst (coverSearchCorrect n T hn).1).symm,cc,?_⟩
  intro s size hist
  have wt : T.size ≤ x+1 := (Nat.size_le_size (show T ≤ 2^(Nat.clog 2 (2*T)) from
    (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _))).trans (by simp [Nat.size_pow]; omega)
  have nv : n.size ≤ x := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hN
  have scalar (a : ℕ) : a.bits.length ≤ a.log2+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) a
  let b := max ρ.num.natAbs.bits.length ρ.den.bits.length
  have small : b ≤ x := by
    have na := scalar ρ.num.natAbs; have de := scalar ρ.den; dsimp only [scalarDigits] at hR; dsimp only [b]; omega
  let d := 1+x*x
  have age : D ≤ d := (cutoffByParameters ρ T h0 h1 ht).trans (Nat.add_le_add_left (Nat.mul_le_mul hΛ hL) _)
  let copies := 1+x*(3+x*((x+1)+x+3)+((x+1)+x)+(1+x*(2*((x+1)+x+1)+3))+x+2)
  have copy (e) : (Binary.emitMatrix (s e+1).bits (List.ofFn fun i => List.ofFn (observedCounts hist e i))).2 ≤ copies := by
    have use := (Binary.empiricalWordMatrix (s e+1) n T hn (hist e).1 (hist e).2).2.1
    have se := (size e).trans hS
    exact use.trans (copy_mono se (by omega : 1+Nat.clog 2 (2*T) ≤ x+1))
  have copied := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => copy e)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at copied
  have cx := copied.trans (Nat.mul_le_mul_right copies (Nat.mul_le_mul hm hN))
  change copiedFitsCost s hist ≤ x*x*copies at cx
  have coverBound : cover.2 ≤ 200*(10*(x+(x+1)+2)+1)^3 := cb.trans (by gcongr)
  change _ ≤ 3+b*(T.bits.length+2*b+3)+_*(5+(2*b+3)*(T.bits.length+2*b+2*b*(_+1)+4)) at cost
  rw [cc] at cost
  have H : T.bits.length ≤ x+1 := Nat.size_eq_bits_len T ▸ wt
  have cutoffBound : _ ≤ 3+x*((x+1)+2*x+3)+d*(5+(2*x+3)*((x+1)+2*x+2*x*(d+1)+4)) := cost.trans (by gcongr)
  simp only [initPhasePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_pow]
  dsimp only [d] at cutoffBound
  dsimp only [copies] at cx
  omega

#print axioms learnerPhaseBounds
end RestlessMatchings.RedrawRuntime
