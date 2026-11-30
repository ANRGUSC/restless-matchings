import Statements.BinaryPriceResidual
import Proofs.BinaryPriceUpdate
import Proofs.BPMRuntimePolicy

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

private def unit (w : ℕ) := 2*w+1+w*(20*w+4)+(13*w+2)

private theorem costParts {w} (x y : Word w) : (x.times y).2 ≤ unit w ∧
    (x.minus y).2 ≤ unit w ∧ (x.atLeast y).2 ≤ unit w := by
  have m := (Word.binaryArithmetic w x y).2.2.2.2.2.1
  have s := (Word.binaryArithmetic w x y).2.2.2.2.1
  have c := (word_compare x y).2
  unfold unit; omega

private theorem subtractWord {w} (x y : Word w) (hy : y.value ≤ x.value) :
    (x.minus y).1.value = x.value-y.value := by
  have eq : Nat.ModEq (2^w) (x.value-y.value) (x.minus y).1.value :=
    Nat.modEq_iff_dvd.mpr (by push_cast [Nat.cast_sub hy]; exact (Word.binaryArithmetic w x y).2.1)
  exact (eq.eq_of_lt_of_lt ((Nat.sub_le ..).trans_lt (word_bound x)) (word_bound _)).symm

private theorem residualSpec {w} (H : Word w) (p : ResidualInputs w) (hp : 0 < H.value)
    (room : H.value^3 < 2^w)
    (inputs : ∀ f ∈ [p.1,p.2], 0 < f.2.value ∧ f.1.value ≤ H.value ∧ f.2.value ≤ H.value) :
    let (cell,cost) := residualWord H p
    0 < cell.2.value ∧ cell.1.value ≤ cell.2.value ∧ cell.2.value ≤ H.value^3 ∧
    prefixValue (prefixNumbers cell) = residualValue p/H.value ∧ cost ≤ 6*unit w+3 := by
  obtain ⟨dpos,nh,dh⟩ := inputs p.1 (by simp)
  obtain ⟨fpos,kh,fh⟩ := inputs p.2 (by simp)
  let X := p.1.1.times p.2.2
  let Y := p.2.1.times p.1.2
  let D := p.1.2.times p.2.2
  let Z := H.times D.1
  have pair (x y : Word w) (hx : x.value ≤ H.value) (hy : y.value ≤ H.value) :
      x.value*y.value ≤ H.value^2 := by rw [pow_two]; exact Nat.mul_le_mul hx hy
  have two := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans_lt room
  have hx : X.1.value = p.1.1.value*p.2.2.value := decodeProduct _ _ ((pair _ _ nh fh).trans_lt two)
  have hy : Y.1.value = p.2.1.value*p.1.2.value := decodeProduct _ _ ((pair _ _ kh dh).trans_lt two)
  have hd : D.1.value = p.1.2.value*p.2.2.value := decodeProduct _ _ ((pair _ _ dh fh).trans_lt two)
  have zcap : H.value*D.1.value ≤ H.value^3 := by
    rw [hd,pow_succ']; exact Nat.mul_le_mul_left _ (pair _ _ dh fh)
  have hz : Z.1.value = H.value*D.1.value := decodeProduct _ _ (zcap.trans_lt room)
  have zp : 0 < Z.1.value := by rw [hz,hd]; positivity
  have xz : X.1.value ≤ Z.1.value := by
    rw [hx,hz,hd,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (nh.trans (Nat.le_mul_of_pos_right _ dpos))
  have yz : Y.1.value ≤ Z.1.value := by
    rw [hy,hz,hd,Nat.mul_comm p.1.2.value,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (kh.trans (Nat.le_mul_of_pos_right _ fpos))
  have eval : residualValue p/(H.value:ℚ) =
      |(X.1.value:ℚ)-Y.1.value|/Z.1.value := by
    unfold residualValue prefixValue prefixNumbers
    dsimp only
    have df : (0:ℚ) < p.1.2.value*p.2.2.value := by positivity
    have diff : (p.1.1.value:ℚ)/p.1.2.value-(p.2.1.value:ℚ)/p.2.2.value =
        ((X.1.value:ℚ)-Y.1.value)/(p.1.2.value*p.2.2.value) := by
      rw [hx,hy]; push_cast; field_simp <;> ring
    rw [diff,abs_div,abs_of_pos df,hz,hd]
    push_cast; field_simp
  let cmp := X.1.atLeast Y.1
  have compare : cmp.1 = decide (Y.1.value ≤ X.1.value) := (word_compare _ _).1
  have fixed := (costParts p.1.1 p.2.2).1
  have fixed2 := (costParts p.2.1 p.1.2).1
  have fixed3 := (costParts X.1 Y.1).2.2
  have fixed4 := (costParts p.1.2 p.2.2).1
  have fixed5 := (costParts H D.1).1
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  by_cases order : Y.1.value ≤ X.1.value
  · have yes : (X.1.atLeast Y.1).1=true := compare.trans (decide_eq_true order)
    let diff := if (X.1.atLeast Y.1).1 then X.1.minus Y.1 else Y.1.minus X.1
    change 0 < Z.1.value ∧ diff.1.value ≤ Z.1.value ∧ Z.1.value ≤ H.value^3 ∧
      (diff.1.value:ℚ)/Z.1.value = residualValue p/H.value ∧
      X.2+Y.2+(X.1.atLeast Y.1).2+diff.2+D.2+Z.2+3 ≤ _
    dsimp only [diff]
    rw [yes]
    have sub := subtractWord X.1 Y.1 order
    refine ⟨zp,sub ▸ (Nat.sub_le ..).trans xz,hz ▸ zcap,?_,?_⟩
    · change (((X.1.minus Y.1).1.value:ℚ)/Z.1.value) = _
      rw [eval,sub,Nat.cast_sub order,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast order))]
    · change X.2+Y.2+(X.1.atLeast Y.1).2+(X.1.minus Y.1).2+D.2+Z.2+3 ≤ _
      change X.2 ≤ _ at fixed
      change Y.2 ≤ _ at fixed2
      change D.2 ≤ _ at fixed4
      change Z.2 ≤ _ at fixed5
      linarith only [fixed,fixed2,fixed3,fixed4,fixed5,(costParts X.1 Y.1).2.1]
  · have no : (X.1.atLeast Y.1).1=false := compare.trans (decide_eq_false order)
    have ord := (Nat.lt_of_not_ge order).le
    let diff := if (X.1.atLeast Y.1).1 then X.1.minus Y.1 else Y.1.minus X.1
    change 0 < Z.1.value ∧ diff.1.value ≤ Z.1.value ∧ Z.1.value ≤ H.value^3 ∧
      (diff.1.value:ℚ)/Z.1.value = residualValue p/H.value ∧
      X.2+Y.2+(X.1.atLeast Y.1).2+diff.2+D.2+Z.2+3 ≤ _
    dsimp only [diff]
    rw [no]
    have sub := subtractWord Y.1 X.1 ord
    refine ⟨zp,sub ▸ (Nat.sub_le ..).trans yz,hz ▸ zcap,?_,?_⟩
    · change (((Y.1.minus X.1).1.value:ℚ)/Z.1.value) = _
      rw [eval,sub,Nat.cast_sub ord,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ord))]
    · change X.2+Y.2+(X.1.atLeast Y.1).2+(Y.1.minus X.1).2+D.2+Z.2+3 ≤ _
      change X.2 ≤ _ at fixed
      change Y.2 ≤ _ at fixed2
      change D.2 ≤ _ at fixed4
      change Z.2 ≤ _ at fixed5
      linarith only [fixed,fixed2,fixed3,fixed4,fixed5,(costParts Y.1 X.1).2.1]

private theorem packSpec {w} (H : Word w) (ps : List (ResidualInputs w)) :
    (residualRows H ps).1 = ps.map (fun p => (residualWord H p).1) ∧
    (residualRows H ps).2 = 1+(ps.map (fun p => (residualWord H p).2+2)).sum := by
  induction ps with
  | nil => simp [residualRows]
  | cons p ps ih => simp [residualRows,ih.1,ih.2,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem binaryPriceResidual : BinaryPriceResidual := by
  intro B m w z o H u ps len hz ho he up ub bounds
  let R := H.value^3
  have hp : 0 < H.value := he ▸ Nat.two_pow_pos B
  have rpos : 0 < R := by dsimp [R]; positivity
  have room : (m+2)*R^(m+2) < 2^w := by
    dsimp [R,w]; rw [he]
    calc _ < 2^(m+2)*((2^B)^3)^(m+2) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
         _ ≤ _ := by rw [← pow_mul,← pow_mul,← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
  have rlarge : R ≤ R^(m+2) := Nat.le_self_pow (by omega) _
  have fits : H.value^3 < 2^w := by change R < _; nlinarith only [rlarge,room,rpos]
  have valid (p) (h : p ∈ ps) := residualSpec H p hp fits (he ▸ bounds p h)
  let rows := residualRows H ps
  obtain ⟨mapped,charge⟩ := packSpec H ps
  change rows.1 = _ at mapped
  change rows.2 = _ at charge
  have count : rows.1.length = ps.length := by simp [mapped]
  have limit : ∀ p ∈ rows.1, 0 < p.2.value ∧ p.1.value ≤ p.2.value ∧ p.2.value ≤ R := by
    intro p h
    rw [mapped] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have spec := valid q hq
    exact ⟨spec.1,spec.2.1,spec.2.2.1⟩
  let total := sumEdgeWords z o rows.1
  obtain ⟨denpos,dencap,numcap,val,sc⟩ := sumEdgeWordsCorrect z o hz ho R rpos rows.1 limit
    (by
      rw [count]
      exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right rpos (by omega))) room)
  change prefixValue (prefixNumbers total.1) = _ at val
  have valueSum : prefixValue (prefixNumbers total.1) = (ps.map residualValue).sum/H.value := by
    rw [val,mapped,List.map_map,div_eq_mul_inv,← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro p h
    change prefixValue (prefixNumbers (residualWord H p).1) = residualValue p*(H.value:ℚ)⁻¹
    rw [← div_eq_mul_inv]
    exact (valid p h).2.2.2.1
  have hh : H.value^2 ≤ R := Nat.pow_le_pow_right hp (by decide)
  have scaleBound : H.value*u.value ≤ H.value^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (he ▸ ub)
  have scale := decodeProduct H u (scaleBound.trans_lt (hh.trans_lt fits))
  have output : total.1.1.value ≤ m*R^m := by
    rw [count] at numcap dencap
    exact numcap.trans (Nat.mul_le_mul len (dencap.trans (Nat.pow_le_pow_right rpos len)))
  have lhsBound : (H.value*u.value)*total.1.1.value ≤ m*R^(m+2) := by
    calc _ ≤ R*(m*R^m) := Nat.mul_le_mul (scaleBound.trans hh) output
         _ = m*R^(m+1) := by rw [pow_succ]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rpos (by omega))
  have lhs := decodeProduct (H.times u).1 total.1.1 (by rw [scale]; exact lhsBound.trans_lt ((Nat.mul_le_mul_right _ (by omega : m ≤ m+2)).trans_lt room))
  rw [scale] at lhs
  have check : (H.value*u.value)*total.1.1.value ≤ total.1.2.value ↔
      (ps.map residualValue).sum ≤ 1/(u.value:ℚ) := by
    have hq : (0:ℚ) < H.value := by exact_mod_cast hp
    have uq : (0:ℚ) < u.value := by exact_mod_cast up
    have dq : (0:ℚ) < total.1.2.value := by exact_mod_cast denpos
    change (total.1.1.value:ℚ)/total.1.2.value = _ at valueSum
    have data := (eq_div_iff hq.ne').mp valueSum
    rw [← data,le_div_iff₀ uq]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ dq]
    simp only [one_mul]
    constructor <;> intro h
    · exact_mod_cast (show total.1.1.value*H.value*u.value ≤ total.1.2.value by nlinarith only [h])
    · have : total.1.1.value*H.value*u.value ≤ total.1.2.value := by exact_mod_cast h
      nlinarith only [this]
  constructor
  · change (total.1.2.atLeast ((H.times u).1.times total.1.1).1).1 = _
    rw [(word_compare _ _).1,lhs]
    by_cases h : (ps.map residualValue).sum ≤ 1/(u.value:ℚ)
    · exact (decide_eq_true (check.mpr h)).trans (decide_eq_true h).symm
    · exact (decide_eq_false (fun k => h (check.mp k))).trans (decide_eq_false h).symm
  · have cells : (ps.map (fun p => (residualWord H p).2+2)).sum ≤ ps.length*(6*unit w+5) := by
      have bound := List.sum_le_card_nsmul (ps.map (fun p => (residualWord H p).2+2)) (6*unit w+5) (by
        intro x hx
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
        have part : (residualWord H p).2 ≤ 6*unit w+3 := (valid p hp').2.2.2.2
        change (residualWord H p).2 + 2 ≤ _
        omega)
      simpa using bound
    change total.2 ≤ _ at sc
    rw [count] at sc
    change rows.2 + total.2 + (H.times u).2 + ((H.times u).1.times total.1.1).2 +
      (total.1.2.atLeast ((H.times u).1.times total.1.1).1).2 + 4 ≤ 6+m*(10*unit w+8)+3*unit w
    rw [charge]
    have cap := Nat.mul_le_mul_right (10*unit w+8) len
    change total.2 ≤ 1+ps.length*(4*unit w+3) at sc
    nlinarith only [cells,sc,(costParts H u).1,(costParts (H.times u).1 total.1.1).1,
      (costParts total.1.2 ((H.times u).1.times total.1.1).1).2.2,cap]

#print axioms binaryPriceResidual
end RestlessMatchings.CorrectedPricing
