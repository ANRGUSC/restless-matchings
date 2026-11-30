import Statements.RedrawRuntimeCover
import Proofs.RedrawRuntimeBits
import Proofs.CoverSearch

namespace RestlessMatchings.RedrawRuntime.Binary
open RedrawRegret

theorem power_spec (k : ℕ) : value (powerWord k) = 2^k ∧ (powerWord k).length = k+1 := by
  induction k with
  | zero => simp [powerWord,value]
  | succ k ih => simp [powerWord,value,ih.1,ih.2,pow_succ,Nat.mul_comm]

theorem index_spec (k : ℕ) :
    value (encodeIndex k).1 = k ∧ (encodeIndex k).1.length ≤ k+1 ∧
    (encodeIndex k).2 ≤ 1+k*(k+4) := by
  induction k with
  | zero => simp [encodeIndex,value]
  | succ k ih =>
    obtain ⟨h,l,c⟩ := add_spec (encodeIndex k).1 [true] false
    simp only [encodeIndex]
    simp [value,ih.1] at h
    simp only [List.length_cons,List.length_nil] at l c
    refine ⟨h,by omega,?_⟩
    have charge : (add (encodeIndex k).1 [true] false).2 ≤ k+2 := by omega
    nlinarith only [charge,ih.2.2,Nat.zero_le k]

theorem bitval (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp only [value,ih,Nat.bit_val]; omega

theorem depth_spec (T : ℕ) (ht : 0 < T) :
    (depth T.bits).1 = Nat.clog 2 (2*T) ∧ (depth T.bits).1 ≤ T.size+1 ∧
    (depth T.bits).2 ≤ 3*T.size+4 := by
  let l := T.size
  have hl : 0 < l := Nat.size_pos.mpr ht
  have lens := Nat.size_eq_bits_len T
  have ⟨d,dl⟩ := cmp_spec T.bits (powerWord (l-1)) true
  have eq : (leDigits T.bits (powerWord (l-1)) true).1 = true ↔ T ≤ 2^(l-1) := by
    rw [d,bitval,(power_spec _).1]; simp; omega
  have lo : 2^(l-1) ≤ T := Nat.lt_size.mp (by change l-1 < l; omega)
  have split : 2^l = 2^(l-1)*2 := by
    rw [←pow_succ]; congr 1; omega
  have lenEq : T.bits.length = l := lens
  have work : (leDigits T.bits (powerWord (l-1)) true).2 ≤ l+1 := by
    rw [dl,lenEq,(power_spec _).2]; omega
  dsimp only [depth]
  rw [lenEq]
  change (if (leDigits T.bits (powerWord (l-1)) true).1 then l else l+1) = _ ∧
    (if (leDigits T.bits (powerWord (l-1)) true).1 then l else l+1) ≤ l+1 ∧
    l+(l-1)+(leDigits T.bits (powerWord (l-1)) true).2+2 ≤ 3*l+4
  by_cases hit : T ≤ 2^(l-1)
  · have p : 2*T = 2^l := by rw [split]; omega
    rw [if_pos (eq.mpr hit),p,Nat.clog_pow _ _ Nat.one_lt_two]
    exact ⟨rfl, by omega, by omega⟩
  · have low : l < Nat.clog 2 (2*T) := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by rw [split]; omega)
    have hi : Nat.clog 2 (2*T) ≤ l+1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by
      rw [pow_succ]; have := Nat.lt_size_self T; change T < 2^l at this; omega)
    rw [if_neg (fun h => hit (eq.mp h))]
    exact ⟨by omega, le_rfl, by omega⟩

private theorem cube_spec (sq target mid : Word) (w : ℕ)
    (sw : sq.length ≤ w) (tw : target.length ≤ w) (mw : mid.length ≤ w) :
    ((cubicTest sq target mid).1 = true ↔ value target ≤ value sq*(value mid)^3) ∧
    (cubicTest sq target mid).2 ≤ 50*(w+1)^2 := by
  obtain ⟨eq1,sz1,c1⟩ := mul_spec mid mid
  obtain ⟨eq2,sz2,c2⟩ := mul_spec mid (mul mid mid).1
  obtain ⟨eq3,sz3,c3⟩ := mul_spec sq (mul mid (mul mid mid).1).1
  obtain ⟨compare,c4⟩ := cmp_spec target (mul sq (mul mid (mul mid mid).1).1).1 true
  dsimp only [cubicTest]
  constructor
  · rw [compare,eq3,eq2,eq1]
    have h : value sq * (value mid*(value mid*value mid)) = value sq*(value mid)^3 := by ring
    rw [h]; simp; omega
  · have up1 := c1.trans (Nat.add_le_add_left
        (Nat.mul_le_mul mw (show mid.length+2*mid.length+3 ≤ 3*w+3 by omega)) 1)
    have up2 := c2.trans (Nat.add_le_add_left
        (Nat.mul_le_mul mw (show (mul mid mid).1.length+2*mid.length+3 ≤ 5*w+3 by omega)) 1)
    have up3 := c3.trans (Nat.add_le_add_left
        (Nat.mul_le_mul sw (show (mul mid (mul mid mid).1).1.length+2*sq.length+3 ≤ 7*w+3 by omega)) 1)
    have up4 : (leDigits target (mul sq (mul mid (mul mid mid).1).1).1 true).2 ≤ 7*w+1 := by omega
    nlinarith only [up1,up2,up3,up4,Nat.zero_le w,Nat.zero_le (w*w)]

private theorem bisect_spec (sq target : Word) (k : ℕ) (lo : Word) (w : ℕ)
    (sw : sq.length ≤ w) (tw : target.length ≤ w)
    (lw : lo.length+k ≤ w) (kw : 2*k+1 ≤ w) :
    let test := fun x : ℕ => decide (value target ≤ value sq*x^3)
    value (bisect sq target k lo).1 = (binaryCoverSearch test k (value lo)).1 ∧
    (bisect sq target k lo).2 ≤ (k+1)*(55*(w+1)^2) := by
  induction k generalizing lo with
  | zero =>
    obtain ⟨eq,_,cost⟩ := add_spec lo [true] false
    simp only [bisect,binaryCoverSearch]
    refine ⟨by simpa [value] using eq,?_⟩
    simp at cost
    have small : (add lo [true] false).2 ≤ w+1 := by omega
    nlinarith only [small,Nat.zero_le w,Nat.zero_le (w*w)]
  | succ k ih =>
    let mid := add lo (powerWord k) false
    have ⟨mv,mw,mc⟩ := add_spec lo (powerWord k) false
    have ml : mid.1.length + k ≤ w := by rw [(power_spec k).2] at mw; dsimp only [mid]; omega
    have midEq : value mid.1 = value lo+2^k := by
      simp only [mid,mv,(power_spec k).1,Bool.toNat_false,Nat.add_zero]
    let next := if (cubicTest sq target mid.1).1 then lo else mid.1
    have fits : next.length + k ≤ w := by dsimp only [next]; split <;> omega
    obtain ⟨same,charge⟩ := ih next fits (by omega)
    obtain ⟨does,cost⟩ := cube_spec sq target mid.1 w sw tw (by omega)
    let test := fun x : ℕ => decide (value target ≤ value sq*x^3)
    have branches : value next = (if test (value lo+2^k) then value lo else value lo+2^k) := by
      dsimp only [next,test]
      by_cases yes : (cubicTest sq target mid.1).1 = true
      · simp [yes,←midEq,does.mp yes]
      · have no : ¬ value target ≤ value sq*(value mid.1)^3 := fun h => yes (does.mpr h)
        simp [yes,←midEq,no]
    refine ⟨?_,?_⟩
    · change value (bisect sq target k next).1 = (binaryCoverSearch test k _).1
      rw [same,branches]
    · have midCost : mid.2 ≤ w+1 := by rw [(power_spec k).2] at mc; dsimp only [mid]; omega
      have one : k+1+mid.2+(cubicTest sq target mid.1).2+1 ≤ 55*(w+1)^2 := by
        nlinarith only [midCost,cost,kw,Nat.zero_le w,Nat.zero_le (w*w)]
      change k+1+mid.2+(cubicTest sq target mid.1).2+(bisect sq target k next).2+1 ≤ _
      nlinarith only [charge,one]

theorem explorationDigitRuntime : ExplorationDigitRuntime := by
  intro n T hn ht
  let w := 10*(n.size+T.size+2)
  let k := (depth T.bits).1
  let logBits := encodeIndex k
  let n2 := mul n.bits n.bits
  let t2 := mul T.bits T.bits
  let goal := mul logBits.1 t2.1
  obtain ⟨depth_eq,depth_le,depth_cost⟩ := depth_spec T ht
  obtain ⟨logval,lw,lc⟩ := index_spec k
  obtain ⟨nv,nw,nc⟩ := mul_spec n.bits n.bits
  obtain ⟨tv,tw,tc⟩ := mul_spec T.bits T.bits
  obtain ⟨gv,gw,gc⟩ := mul_spec logBits.1 t2.1
  have nlen := Nat.size_eq_bits_len n
  have tlen := Nat.size_eq_bits_len T
  have hk : k ≤ T.size+1 := depth_le
  have nwidth : n2.1.length ≤ w := by dsimp only [n2,w]; omega
  have twidth : goal.1.length ≤ w := by
    change (encodeIndex k).1.length ≤ k+1 at lw
    dsimp only [w,goal,logBits,t2] at gw ⊢; omega
  have kw : 2*k+1 ≤ w := by dsimp [w]; omega
  have ⟨res,cost⟩ := bisect_spec n2.1 goal.1 k [] w nwidth twidth (by simp; omega) kw
  have targetValue : value goal.1 = T^2*(Nat.clog 2 (2*T)) := by
    dsimp only [goal,logBits,t2] at gv ⊢
    rw [gv,logval,tv,bitval,←depth_eq]
    dsimp [k]; ring
  have nvalue : value n2.1 = n^2 := by rw [show value n2.1 = _ from nv,bitval]; ring
  obtain ⟨correct,_⟩ := coverSearchCorrect n T hn
  have answer : value (bisect n2.1 goal.1 k []).1 = cubicCover n T := by
    rw [res]
    simpa [executableCover,k,depth_eq,value,nvalue,targetValue] using congrArg Prod.fst correct
  refine ⟨answer,?_⟩
  have kbd : k+1 ≤ w := by omega
  have little (a b : ℕ) (ha : a ≤ w) (hb : b ≤ w) : 1+a*(b+2*a+3) ≤ 1+w*(3*w+3) :=
    Nat.add_le_add_left (Nat.mul_le_mul ha (by omega)) 1
  have ca := nc.trans (little _ _ (by dsimp [w]; omega) (by dsimp [w]; omega))
  have cb := tc.trans (little _ _ (by dsimp [w]; omega) (by dsimp [w]; omega))
  have cc := gc.trans (little _ _ (by dsimp only [logBits]; omega) (by dsimp [t2,w]; omega))
  have ci : (encodeIndex k).2 ≤ 1+w*(w+4) := lc.trans
    (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1)
  have cr := cost.trans (Nat.mul_le_mul_right _ kbd)
  have cz : (depth T.bits).2 ≤ 3*w+4 := by dsimp only [w] at *; omega
  change (depth T.bits).2+logBits.2+n2.2+t2.2+goal.2+(bisect n2.1 goal.1 k []).2+1 ≤ 200*(w+1)^3
  change logBits.2 ≤ _ at ci
  change n2.2 ≤ _ at ca
  change t2.2 ≤ _ at cb
  change goal.2 ≤ _ at cc
  nlinarith only [ci,ca,cb,cc,cz,cr,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w^3)]

#print axioms explorationDigitRuntime
end RestlessMatchings.RedrawRuntime.Binary
