import Statements.BPMRuntimeExtraction
import Proofs.BPMRuntimePolicy
import Proofs.BPMRuntimeThresholds

namespace RestlessMatchings.Planning.BPMRuntime

theorem fromNat_exact {w n : ℕ} (h : n < 2^w) : (Word.ofNat w n).value = n := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero] at h
    change 0 = n
    omega
  | succ w ih =>
    have small : n/2 < 2^w := by rw [pow_succ] at h; omega
    simp only [Word.ofNat,Word.value,ih small]
    by_cases even : n%2=1 <;> simp [even] <;> omega

theorem encodeFraction_spec {b w : ℕ} {x : Fraction} (h : x.Fits b) (lt : b < w) :
    (encodeFraction w x).Encodes x := by
  have less : 2^b < 2^w := Nat.pow_lt_pow_right (by decide) lt
  have num := fromNat_exact (h.2.1.trans_lt less)
  have den := fromNat_exact (h.2.2.trans_lt less)
  refine ⟨?_, by simp [encodeFraction,den]⟩
  simp only [encodeFraction,Word.ofInt]
  split_ifs with neg
  · have mod := (Word.binaryArithmetic w (Word.zero w) (Word.ofNat w x.numerator.natAbs)).2.1
    simpa only [Word.zero_value,num,Nat.cast_zero,zero_sub,Int.natCast_natAbs,abs_of_neg neg,neg_neg] using mod
  · simp [num,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt neg)]

theorem retainedEdgeExtraction : RetainedEdgeExtraction := by
  intro s d b K m c q v age reward factor weight hqpos opt feasible hc hq hr hwt hv ht w u
  obtain ⟨un,uz,fu,spec⟩ := extractsThresholds s d K m c q v age reward factor weight hqpos opt feasible
  refine ⟨fun j => by dsimp only [u]; exact_mod_cast un j, ?_,fu,?_⟩
  · obtain ⟨j,hj⟩ := uz
    exact ⟨j,by dsimp only [u]; exact_mod_cast hj⟩
  intro i
  have lt : b < w := by dsimp only [w]; omega
  have fnat (n : ℕ) (hn : n ≤ 2^b) : (Fraction.ofNat n).Fits b :=
    ⟨Nat.zero_lt_one, by simpa only [Fraction.ofNat,Int.natAbs_natCast] using hn,
      Nat.one_le_pow _ _ (by decide)⟩
  have result := bitCostedThresholdPolicy s d b m c q v i hc hq (hr i) (hwt i) hv (ht i)
    (encodeFraction w (Fraction.ofNat 0)) (encodeFraction w (Fraction.ofRat (v i)))
    (encodeFraction w (Fraction.ofRat c)) (encodeFraction w (Fraction.ofRat q))
    (encodeFraction w (Fraction.ofRat (m.reward i)))
    (fun j => ⟨encodeFraction w (Fraction.ofRat (m.weight i j)),encodeFraction w (Fraction.ofRat (v j))⟩)
    (fun t => ⟨encodeFraction w (Fraction.ofNat (m.age t)),encodeFraction w (Fraction.ofRat (m.switch i t))⟩)
    (encodeFraction_spec (fnat 0 (Nat.zero_le _)) lt) (encodeFraction_spec (hv i) lt)
    (encodeFraction_spec hc lt) (encodeFraction_spec hq lt) (encodeFraction_spec (hr i) lt)
    (fun j => ⟨encodeFraction_spec (hwt i j) lt,encodeFraction_spec (hv j) lt⟩)
    (fun t => ⟨encodeFraction_spec (fnat _ (ht i t).2) lt,encodeFraction_spec (ht i t).1 lt⟩)
  obtain ⟨t,pick,tight,least,early⟩ := spec i
  have same : edgeDrift m (normalizedPotential v) i = edgeDrift m v i := by
    apply Finset.sum_congr rfl
    intro j _
    unfold normalizedPotential
    ring
  rw [same] at pick
  exact ⟨t, result.1.trans (congrArg Prod.fst pick), tight,least,early,result.2⟩

#print axioms retainedEdgeExtraction

end RestlessMatchings.Planning.BPMRuntime
