import Statements.BPMRuntimeSlack
import Proofs.BPMRuntimeRows
import Proofs.BPMRuntimeBinary

namespace RestlessMatchings.Planning.BPMRuntime

private abbrev Cong (w : ℕ) (a b : ℤ) := (2^w:ℤ) ∣ a-b

private theorem congr_trans {w a b c} (h : Cong w a b) (k : Cong w b c) : Cong w a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u+v,by linarith⟩

private theorem congr_add {w a b c d} (h : Cong w a b) (k : Cong w c d) :
    Cong w (a+c) (b+d) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u+v,by linarith⟩

private theorem congr_sub {w a b c d} (h : Cong w a b) (k : Cong w c d) :
    Cong w (a-c) (b-d) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u-v,by linarith⟩

private theorem congr_mul {w a b c d} (h : Cong w a b) (k : Cong w c d) :
    Cong w (a*c) (b*d) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u*c+b*v, ?_⟩
  calc
    a*c-b*d = (a-b)*c+b*(c-d) := by ring
    _ = _ := by rw [hu,hv]; ring

private theorem primitive {w : ℕ} (x y : Word w) :
    (x.plus y).2 ≤ wordPrimitiveBudget w ∧ (x.minus y).2 ≤ wordPrimitiveBudget w ∧
    (x.times y).2 ≤ wordPrimitiveBudget w ∧ (x.isZero).2 ≤ wordPrimitiveBudget w := by
  obtain ⟨_,_,_,sum,diff,prod,_,zero⟩ := Word.binaryArithmetic w x y
  unfold wordPrimitiveBudget
  omega

theorem product_spec {w} {a b : EncodedFraction w} {x y : Fraction}
    (ha : a.Encodes x) (hb : b.Encodes y) :
    (a.product b).1.Encodes (x.mul y) ∧ (a.product b).2 ≤ 2*wordPrimitiveBudget w := by
  obtain ⟨hn,hd⟩ := ha
  obtain ⟨kn,kd⟩ := hb
  refine ⟨⟨congr_trans (Word.binaryArithmetic w a.num b.num).2.2.1 (congr_mul hn kn), ?_⟩, ?_⟩
  · simpa only [EncodedFraction.product,Fraction.mul,Nat.cast_mul] using
      congr_trans (Word.binaryArithmetic w a.den b.den).2.2.1 (congr_mul hd kd)
  · dsimp only [EncodedFraction.product]
    linarith only [(primitive a.num b.num).2.2.1, (primitive a.den b.den).2.2.1]

theorem combine_spec {w} (sub : Bool) {a b : EncodedFraction w} {x y : Fraction}
    (ha : a.Encodes x) (hb : b.Encodes y) :
    (a.combine sub b).1.Encodes (if sub then x.sub y else x.add y) ∧
      (a.combine sub b).2 ≤ 4*wordPrimitiveBudget w := by
  have l := congr_trans (Word.binaryArithmetic w a.num b.den).2.2.1 (congr_mul ha.1 hb.2)
  have r := congr_trans (Word.binaryArithmetic w b.num a.den).2.2.1 (congr_mul hb.1 ha.2)
  have den := congr_trans (Word.binaryArithmetic w a.den b.den).2.2.1 (congr_mul ha.2 hb.2)
  have lc := (primitive a.num b.den).2.2.1
  have rc := (primitive b.num a.den).2.2.1
  have dc := (primitive a.den b.den).2.2.1
  have ac := primitive (a.num.times b.den).1 (b.num.times a.den).1
  have op := Word.binaryArithmetic w (a.num.times b.den).1 (b.num.times a.den).1
  cases sub with
  | true =>
    refine ⟨⟨congr_trans op.2.1 (congr_sub l r),?_⟩,?_⟩
    · simpa [EncodedFraction.combine, Fraction.sub] using den
    · dsimp [EncodedFraction.combine]; linarith [ac.2.1]
  | false =>
    refine ⟨⟨congr_trans op.1 (congr_add l r),?_⟩,?_⟩
    · simpa [EncodedFraction.combine, Fraction.add] using den
    · dsimp [EncodedFraction.combine]; linarith [ac.1]

theorem drift_spec {w : ℕ} {z localV : EncodedFraction w} {v : Fraction}
    (hz : z.Encodes (Fraction.ofNat 0)) (hv : localV.Encodes v)
    {A : Type} (rows : A → WordTerm w) (weight pot : A → Fraction)
    (hr : ∀ j, (rows j).weight.Encodes (weight j) ∧ (rows j).potential.Encodes (pot j))
    (xs : List A) :
    (wordDrift z localV (xs.map rows)).1.Encodes
      (accumulate (xs.map fun j => (weight j).mul ((pot j).sub v))) ∧
    (wordDrift z localV (xs.map rows)).2 ≤ 1+xs.length*(10*wordPrimitiveBudget w+1) := by
  induction xs with
  | nil => simpa [wordDrift,accumulate] using hz
  | cons j js ih =>
    obtain ⟨hd,cd⟩ := combine_spec true (hr j).2 hv
    obtain ⟨hp,cp⟩ := product_spec (hr j).1 hd
    obtain ⟨ha,ca⟩ := combine_spec false hp ih.1
    refine ⟨by exact ha, ?_⟩
    simp only [List.map_cons,wordDrift,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul]
    linarith only [cd,cp,ca,ih.2]

theorem word_bound {w : ℕ} (x : Word w) : x.value < 2^w := by
  induction x with
  | nil => decide
  | cons b bs ih => cases b <;> simp [Word.value,pow_succ] <;> omega

private theorem word_eq_zero {w : ℕ} {x : Word w} {z : ℤ}
    (enc : Cong w x.value z) (small : z.natAbs < 2^w) : x.value = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [h] at enc
    have dv : (2^w:ℤ) ∣ z := by simpa [Cong] using enc
    by_contra nz
    have := Int.natAbs_le_of_dvd_ne_zero dv nz
    exact (not_le_of_gt small) (by simpa using this)
  · rintro rfl
    have h : (2^w:ℤ) ∣ (x.value : ℤ) := by simpa [Cong] using enc
    have hn : 2^w ∣ x.value := by exact_mod_cast h
    by_contra nz
    exact (not_le_of_gt (word_bound x)) (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) hn)

private theorem tight_spec {w} {c q r D : EncodedFraction w} {a b f drift : Fraction}
    (hc : c.Encodes a) (hq : q.Encodes b) (hr : r.Encodes f) (hd : D.Encodes drift)
    (t : WordEndpoint w) {age sw : Fraction}
    (ht : t.age.Encodes age) (hs : t.factor.Encodes sw)
    (small : ((((a.add (age.mul b)).sub f).sub (sw.mul drift)).numerator.natAbs < 2^w)) :
    (wordTight c q r D t).1 = decide ((((a.add (age.mul b)).sub f).sub (sw.mul drift)).numerator = 0) ∧
    (wordTight c q r D t).2 ≤ 17*wordPrimitiveBudget w := by
  obtain ⟨p,cp⟩ := product_spec ht hq
  obtain ⟨sum,cs⟩ := combine_spec false hc p
  obtain ⟨delta,cd⟩ := combine_spec true sum hr
  obtain ⟨s,ct⟩ := product_spec hs hd
  obtain ⟨slack,ce⟩ := combine_spec true delta s
  let out := (((c.combine false (t.age.product q).1).1.combine true r).1.combine true
    (t.factor.product D).1).1.num
  have flag := (Word.binaryArithmetic w out out).2.2.2.2.2.2.1
  refine ⟨?_,?_⟩
  · exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true, wordTight, out] using
      (flag.trans (word_eq_zero slack.1 small)))
  · have hzero := (primitive out out).2.2.2
    dsimp only [wordTight]
    dsimp only [out] at hzero
    linarith only [cp,cs,cd,ct,ce,hzero]

private theorem sweep_spec {w} (c q r drift : EncodedFraction w)
    {A : Type} (enc : A → WordEndpoint w) (flag : A → Bool)
    (h : ∀ t, (wordTight c q r drift (enc t)).1 = flag t ∧
      (wordTight c q r drift (enc t)).2 ≤ 17*wordPrimitiveBudget w) (xs : List A) :
    (wordSweep c q r drift (xs.map enc)).1 = xs.map flag ∧
    (wordSweep c q r drift (xs.map enc)).2 ≤ 1+xs.length*(17*wordPrimitiveBudget w+2) := by
  induction xs with
  | nil => simp [wordSweep]
  | cons a xs ih =>
    simp only [List.map_cons,wordSweep,List.length_cons]
    refine ⟨by rw [(h a).1,ih.1], ?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    linarith only [ih.2,(h a).2]

theorem bitCostedThresholdTests : BitCostedThresholdTests := by
  intro s d b m c q v i hc hq hr hweight hv ht
  intro w z localV C Q R rows endpoints hz hl hC hQ hR hrows hend
  have dr := drift_spec hz hl rows (fun j => Fraction.ofRat (m.weight i j))
    (fun j => Fraction.ofRat (v j)) hrows (List.finRange (s+1))
  simp only [List.finRange, List.map_ofFn, List.length_ofFn, Function.comp_def] at dr
  have ders : (wordDrift z localV (List.ofFn rows)).1.Encodes (integerDrift m v i) := dr.1
  have hsizes := (integerThresholdRows s d b m c q v i hc hq hr hweight hv ht).2.2.1
  have bound (t) : (integerSlack m c q i (integerDrift m v i) t).numerator.natAbs < 2^w := by
    exact (hsizes t).2.1.trans_lt (by dsimp only [w]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have spec (t : Fin d) := tight_spec hC hQ hR ders (endpoints t) (hend t).1 (hend t).2 (bound t)
  have sweep := sweep_spec C Q R (wordDrift z localV (List.ofFn rows)).1 endpoints
    (fun t => decide ((integerSlack m c q i (integerDrift m v i) t).numerator = 0))
    spec (List.finRange d)
  simp only [List.finRange, List.map_ofFn, List.length_ofFn, Function.comp_def] at sweep
  exact ⟨sweep.1, by linarith only [sweep.2,dr.2]⟩

#print axioms bitCostedThresholdTests

end RestlessMatchings.Planning.BPMRuntime
