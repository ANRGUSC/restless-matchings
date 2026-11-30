import Statements.BinaryPriceUpdate
import Proofs.BinaryPricePrefixes
import Mathlib.Data.Rat.Floor

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

private def natTotal : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,1)
  | (u,v)::xs =>
    let (n,d) := natTotal xs
    (u*d+n*v,v*d)

private theorem natTotalSpec (H : ℕ) (xs : List (ℕ × ℕ))
    (bounded : ∀ p ∈ xs, 0 < p.2 ∧ p.1 ≤ p.2 ∧ p.2 ≤ H) :
    let t := natTotal xs
    0 < t.2 ∧ t.2 ≤ H^xs.length ∧ t.1 ≤ xs.length*t.2 ∧
      (t.1:ℚ)/t.2 = (xs.map prefixValue).sum := by
  induction xs with
  | nil => simp [natTotal]
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨vp,uv,vh⟩ := bounded (u,v) List.mem_cons_self
    obtain ⟨dp,cap,num,eval⟩ := ih (fun t ht => bounded t (List.mem_cons_of_mem _ ht))
    simp only [natTotal,List.length_cons,List.map_cons,List.sum_cons]
    refine ⟨Nat.mul_pos vp dp,?_,?_,?_⟩
    · rw [pow_succ']; exact Nat.mul_le_mul vh cap
    · have a := Nat.mul_le_mul_right (natTotal xs).2 uv
      have b := Nat.mul_le_mul_right v num
      nlinarith only [a,b]
    · rw [← eval]
      have nz : ((natTotal xs).2 : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
      have vn : (v:ℚ) ≠ 0 := by exact_mod_cast vp.ne'
      dsimp [prefixValue]
      push_cast; field_simp

private def opBudget (w : ℕ) := 2*w+1+w*(20*w+4)+(13*w+2)

private theorem costs {w : ℕ} (x y : Word w) : (x.times y).2 ≤ opBudget w ∧
    (x.plus y).2 ≤ opBudget w ∧ (x.minus y).2 ≤ opBudget w := by
  have sm := (Word.binaryArithmetic w x y).2.2.2.1
  have sub := (Word.binaryArithmetic w x y).2.2.2.2.1
  have mul := (Word.binaryArithmetic w x y).2.2.2.2.2.1
  unfold opBudget; omega

private theorem sumSpec {w : ℕ} (z o : Word w) (hz : z.value=0) (ho : o.value=1)
    (H : ℕ) (hh : 1 ≤ H) (edges : List (PricePair w))
    (bounds : ∀ p ∈ edges, 0 < p.2.value ∧ p.1.value ≤ p.2.value ∧ p.2.value ≤ H)
    (room : (edges.length+1)*H^edges.length < 2^w) :
    prefixNumbers (sumEdgeWords z o edges).1 = natTotal (edges.map prefixNumbers) ∧
    (sumEdgeWords z o edges).2 ≤ 1+edges.length*(4*opBudget w+3) := by
  induction edges with
  | nil => simp [sumEdgeWords,prefixNumbers,hz,ho,natTotal]
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    have tail (p) (hp : p ∈ xs) := bounds p (List.mem_cons_of_mem _ hp)
    have hpow : H^xs.length ≤ H^(xs.length+1) := Nat.pow_le_pow_right hh (by omega)
    have room' : (xs.length+1)*H^xs.length < 2^w :=
      lt_of_le_of_lt (Nat.mul_le_mul (by simp) hpow) room
    obtain ⟨values,cost⟩ := ih tail room'
    let t := natTotal (xs.map prefixNumbers)
    let out := (sumEdgeWords z o xs).1
    have dn : out.2.value = t.2 := congrArg Prod.snd values
    have nn : out.1.value = t.1 := congrArg Prod.fst values
    obtain ⟨vp,uv,vh⟩ := bounds (u,v) List.mem_cons_self
    obtain ⟨dp,cap,num,_⟩ := natTotalSpec H (xs.map prefixNumbers) (by
      intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact tail q hq)
    simp only [List.length_map] at cap num
    change t.2 ≤ _ at cap
    change t.1 ≤ xs.length*t.2 at num
    have bound : v.value*t.2 ≤ H^(xs.length+1) := by rw [pow_succ']; exact Nat.mul_le_mul vh cap
    have maxNum : u.value*t.2+t.1*v.value ≤ (xs.length+1)*(v.value*t.2) := by
      have uBound := Nat.mul_le_mul_right t.2 uv
      have nBound := Nat.mul_le_mul_right v.value num
      nlinarith only [uBound,nBound]
    have fit : u.value*t.2+t.1*v.value < 2^w :=
      lt_of_le_of_lt (maxNum.trans (Nat.mul_le_mul (by simp) bound)) room
    have left := decodeProduct u out.2 (by rw [dn]; omega)
    have right := decodeProduct out.1 v (by rw [nn]; omega)
    have top := decodeAdd (u.times out.2).1 (out.1.times v).1 (by rw [left,right,dn,nn]; exact fit)
    have bottom := decodeProduct v out.2 (by
      rw [dn]; apply bound.trans_lt; apply lt_of_le_of_lt _ room
      simpa using Nat.le_mul_of_pos_left (H^(xs.length+1)) (by positivity : 0 < xs.length+1+1))
    constructor
    · change (((u.times out.2).1.plus (out.1.times v).1).1.value, (v.times out.2).1.value) = _
      rw [top,left,right,bottom,dn,nn]; rfl
    · change (sumEdgeWords z o xs).2+(u.times out.2).2+(out.1.times v).2+
          ((u.times out.2).1.plus (out.1.times v).1).2+(v.times out.2).2+3 ≤ _
      rw [List.length_cons,Nat.add_mul]
      linarith only [cost,(costs u out.2).1,(costs out.1 v).1,
        (costs (u.times out.2).1 (out.1.times v).1).2.1,(costs v out.2).1]

private theorem updateRoom (B m : ℕ) :
    (m+2)*(2^B)^(m+2) < 2^((m+4)*(B+1)+2) := by
  calc
    _ < 2^(m+2)*(2^B)^(m+2) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
    _ ≤ _ := by rw [← pow_mul,← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

/-- The common-denominator sum also serves the residual test. Both raw
integer outputs fit the supplied lane, without divisions or reductions. -/
theorem sumEdgeWordsCorrect {w} (z o : Word w) (hz : z.value=0) (ho : o.value=1)
    (H : ℕ) (hh : 1 ≤ H) (edges : List (PricePair w))
    (bounds : ∀ p ∈ edges, 0 < p.2.value ∧ p.1.value ≤ p.2.value ∧ p.2.value ≤ H)
    (room : (edges.length+1)*H^edges.length < 2^w) :
    let (out,cost) := sumEdgeWords z o edges
    0 < out.2.value ∧ out.2.value ≤ H^edges.length ∧ out.1.value ≤ edges.length*out.2.value ∧
    prefixValue (prefixNumbers out) = (edges.map (prefixValue ∘ prefixNumbers)).sum ∧
    cost ≤ 1+edges.length*(4*(2*w+1+w*(20*w+4)+(13*w+2))+3) := by
  obtain ⟨val,cost⟩ := sumSpec z o hz ho H hh edges bounds room
  obtain ⟨pos,den,num,total⟩ := natTotalSpec H (edges.map prefixNumbers) (by
    intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact bounds q hq)
  rw [← val] at pos den num total
  exact ⟨pos,by simpa [prefixNumbers] using den,by simpa [prefixNumbers] using num,
    by simpa [prefixValue] using total,cost⟩

theorem binaryPriceUpdate : BinaryPriceUpdate := by
  intro B m w z o L grid a edges len hz ho lp lc gp gc ac bounds
  let H := 2^B
  let t := natTotal (edges.map prefixNumbers)
  let out := (sumEdgeWords z o edges).1
  have hH : 1 ≤ H := Nat.one_le_two_pow
  have rm := updateRoom B m
  change (m+2)*H^(m+2) < 2^w at rm
  have monotone : H^edges.length ≤ H^(m+2) := Nat.pow_le_pow_right hH (by omega)
  obtain ⟨values,count⟩ := sumSpec z o hz ho H hH edges bounds
    (lt_of_le_of_lt (Nat.mul_le_mul (by omega) monotone) rm)
  have nn : out.1.value = t.1 := congrArg Prod.fst values
  have dd : out.2.value = t.2 := congrArg Prod.snd values
  obtain ⟨dp,cap,num,eval⟩ := natTotalSpec H (edges.map prefixNumbers) (by
    intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact bounds q hq)
  simp only [List.length_map,List.map_map] at cap num eval
  change 0 < t.2 at dp
  change t.2 ≤ _ at cap
  change t.1 ≤ edges.length*t.2 at num
  have dcap := cap.trans (Nat.pow_le_pow_right hH len)
  let K := H^(m+2)
  have h1 : H*H^m ≤ K := by
    rw [← pow_succ']; apply Nat.pow_le_pow_right hH; omega
  have h2 : H^2*H^m = K := by rw [← pow_add,Nat.add_comm]
  have prev : (L.value-1)*a.value ≤ H^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (Nat.le_trans (Nat.sub_le ..) lc) ac
  have left : ((L.value-1)*a.value)*t.2 ≤ K :=
    (Nat.mul_le_mul prev dcap).trans h2.le
  have right : grid.value*t.1 ≤ m*K := by
    calc _ ≤ H*(m*H^m) := Nat.mul_le_mul gc (num.trans (Nat.mul_le_mul len dcap))
         _ = m*(H*H^m) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ h1
  have bottom : L.value*t.2 ≤ K := (Nat.mul_le_mul lc dcap).trans h1
  have kpos : 0 < K := by dsimp [K]; positivity
  have mainfit : (m+2)*K < 2^w := rm
  have prevfit : (L.value-1)*a.value < 2^w := by
    have := Nat.le_mul_of_pos_right ((L.value-1)*a.value) dp
    nlinarith only [this,left,mainfit,kpos]
  have sub : (L.minus o).1.value = L.value-1 := by
    have divis := (Word.binaryArithmetic w L o).2.1
    rw [ho] at divis
    have eq : Nat.ModEq (2^w) (L.value-1) (L.minus o).1.value := by
      apply Nat.modEq_iff_dvd.mpr
      push_cast [Nat.cast_sub (show 1 ≤ L.value by omega)]
      exact divis
    exact (eq.eq_of_lt_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (word_bound L)) (word_bound _)).symm
  have pr := decodeProduct (L.minus o).1 a (sub ▸ prevfit)
  rw [sub] at pr
  have l := decodeProduct ((L.minus o).1.times a).1 out.2 (by rw [pr,dd]; nlinarith only [left,mainfit,kpos])
  have r := decodeProduct grid out.1 (by rw [nn]; nlinarith only [right,mainfit,kpos])
  have d := decodeProduct L out.2 (by rw [dd]; nlinarith only [bottom,mainfit,kpos])
  rw [pr,dd] at l
  rw [nn] at r
  rw [dd] at d
  have numerator := decodeAdd (((L.minus o).1.times a).1.times out.2).1 (grid.times out.1).1
    (by rw [l,r]; nlinarith only [left,right,mainfit,kpos])
  let top := (((L.minus o).1.times a).1.times out.2).1.plus (grid.times out.1).1
  let bot := L.times out.2
  have div := Word.binaryDivision w w top.1 bot.1 (by rw [show bot.1.value = _ from d]; positivity)
    (by rw [show bot.1.value = _ from d]; nlinarith only [bottom,mainfit,kpos])
  have answer := div.1
  rw [d,numerator,l,r] at answer
  constructor
  · change (Word.divModWord bot.1 top.1).1.value = _
    rw [answer]
    have lpos : (0:ℚ) < L.value := by exact_mod_cast lp
    have gpos : (0:ℚ) < grid.value := by exact_mod_cast gp
    have denPos : (0:ℚ) < t.2 := by exact_mod_cast dp
    have nonneg : (0:ℚ) ≤ (L.value:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast lp)
    rw [← eval]
    change _ = ⌊max _ 0 * (grid.value:ℚ)⌋₊
    have eq : (a.value:ℚ)/grid.value -
        ((a.value:ℚ)/grid.value-(t.1:ℚ)/t.2)/L.value =
        (((L.value:ℚ)-1)*a.value*t.2+grid.value*t.1)/(L.value*t.2*grid.value) := by
      field_simp; ring
    rw [eq,max_eq_left (by positivity)]
    have factor : ∀ z : ℚ, z/(L.value*t.2*grid.value)*grid.value = z/(L.value*t.2) := by
      intro z; field_simp
    rw [factor]
    have e : (((L.value-1)*a.value*t.2+grid.value*t.1:ℕ):ℚ) =
      ((L.value:ℚ)-1)*a.value*t.2+grid.value*t.1 := by push_cast [Nat.cast_sub lp]; rfl
    rw [← e,← Nat.cast_mul,← Int.floor_toNat,Rat.floor_natCast_div_natCast,Int.ofNat_ediv_ofNat]
    rfl
  · change _ ≤ 6 + m*(4*opBudget w+3)+6*opBudget w+(2*w+2+w*(23*w+7))
    have cnt := count.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
    simp only [updatePriceWord]
    linarith only [cnt,(costs L o).2.2,(costs (L.minus o).1 a).1,
      (costs ((L.minus o).1.times a).1 out.2).1,(costs grid out.1).1,
      (costs (((L.minus o).1.times a).1.times out.2).1 (grid.times out.1).1).2.1,
      (costs L out.2).1,div.2.2]

#print axioms binaryPriceUpdate
end RestlessMatchings.CorrectedPricing
