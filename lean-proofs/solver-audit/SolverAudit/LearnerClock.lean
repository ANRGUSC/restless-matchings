import SolverAudit.LearnerExplore
import Proofs.RedrawRuntimeCover
import SolverAudit.Statements.LearnerClock

namespace RestlessMatchings.NativeSolver
open RedrawRuntime RedrawRegret Polynomial Planning.BPMRuntime

theorem coverControl (m n S R T : ℕ) [NeZero n] (ρ p₀ : ℚ) :
    CoverControl m n S R T ρ p₀ := by
  unfold CoverControl
  intro x w q t b k ht hb hk timing c next
  have dim : n≤x ∧ Nat.clog 2 (2*T)≤x := by dsimp only [x,learnerInputSize]; omega
  have wide : 2^x < 2^w := Nat.pow_lt_pow_right (by decide) (by dsimp only [w]; omega)
  have Tbound : T < 2^w := (show T≤2*T by omega).trans_lt (((Nat.le_pow_clog Nat.one_lt_two _).trans
    (Nat.pow_le_pow_right (by decide) dim.2)).trans_lt wide)
  have nbound : n < 2^w := dim.1.trans_lt ((show x < 2^x from Nat.lt_two_pow_self).trans wide)
  have qbound : q < 2^w := ((coverSearchCorrect n T (Nat.pos_of_ne_zero (NeZero.ne n))).2.2.1.trans
    (Nat.pow_le_pow_right (by decide) dim.2)).trans_lt wide
  let N := Word.ofNat w n
  let τ := Word.ofNat w T
  let Q := Word.ofNat w q
  let one := Word.ofNat w 1
  have oneOk : one.value=1 := fromNat_exact (Nat.one_lt_two_pow (by dsimp only [w]; omega))
  have tv : c.time.value=t := fromNat_exact (ht.trans_lt Tbound)
  have bv : c.block.value=b := fromNat_exact (hb.trans_lt nbound)
  have kv : c.sample.value=k := fromNat_exact (hk.trans_lt qbound)
  have stop := word_compare c.time τ
  have ready := word_compare c.block N
  have last := word_compare c.sample Q
  rw [tv,show τ.value=T from fromNat_exact Tbound] at stop
  rw [bv,show N.value=n from fromNat_exact nbound] at ready
  rw [kv,show Q.value=q from fromNat_exact qbound] at last
  have inc (a : Word w) (v : ℕ) (val : a.value=v) (room : v+1 < 2^w) :
      (a.plus one).1.value=v+1 ∧ (a.plus one).2≤13*w+3 := by
    have raw := Word.binaryArithmetic w a one
    have congruent : Nat.ModEq (2^w) (a.value+one.value) (a.plus one).1.value := by
      apply Nat.modEq_iff_dvd.mpr
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] using raw.1
    rw [val,oneOk] at congruent
    exact ⟨(congruent.eq_of_lt_of_lt room (word_bound _)).symm,raw.2.2.2.1.trans (by omega)⟩
  have cost : cursorPolynomial.eval x=100*w+50 := by simp [cursorPolynomial,w]
  set act := tickCover τ N Q one c
  change act.1=(if t=T then .finished else if b=n then .fitted else .observe) ∧
    (act.1=.observe → act.2.1.time.value=t+1 ∧ act.2.1.block.value=(if k=q then b+1 else b) ∧
      act.2.1.sample.value=(if k=q then 0 else k+1) ∧ t+1=act.2.1.block.value*(q+1)+act.2.1.sample.value) ∧
    act.2.2≤cursorPolynomial.eval x
  dsimp only [act]
  by_cases atT : t=T
  · have hit : T≤t := atT.ge
    simp [tickCover,stop.1,hit,atT,cost]; omega
  have alive : ¬T≤t := by omega
  by_cases atN : b=n
  · have hit : n≤b := atN.ge
    simp [tickCover,stop.1,ready.1,alive,hit,atT,atN,cost]; omega
  have pending : ¬n≤b := by omega
  have ti := inc c.time t tv (by omega)
  by_cases atQ : k=q
  · have hit : q≤k := atQ.ge
    have bi := inc c.block b bv (by omega)
    simp [tickCover,stop.1,ready.1,last.1,alive,pending,hit,atT,atN,atQ,ti.1,bi.1,Word.zero_value,cost,
      Nat.add_mul] <;> omega
  · have more : ¬q≤k := by omega
    have ki := inc c.sample k kv (by omega)
    simp [tickCover,stop.1,ready.1,last.1,alive,pending,more,atT,atN,atQ,ti.1,ki.1,bv,cost] <;> omega

#print axioms coverControl
end RestlessMatchings.NativeSolver
