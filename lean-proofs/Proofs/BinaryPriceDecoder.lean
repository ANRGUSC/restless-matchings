import Statements.BinaryPriceDecoder
import Proofs.BinaryPricePrefixes
import Proofs.BPMRuntimePolicy

namespace RestlessMatchings.CorrectedPricing
open Planning.BPMRuntime

private theorem reduced (a b : ℕ) (hb : 0 < b) :
    ∀ p ∈ pricePrefixes a b, Nat.Coprime p.1 p.2 := by
  rw [pricePrefixes]
  split
  next h =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | tail
    · simp
    · obtain ⟨⟨s,t⟩,hs,rfl⟩ := List.mem_map.mp tail
      have cop := reduced b (a%b) h.2 (s,t) hs
      simpa only [Nat.add_comm (a/b*s) t, Nat.coprime_add_mul_right_left] using
        (show Nat.Coprime (a/b*s+t) s from by
          rw [Nat.add_comm,Nat.coprime_add_mul_right_left]; exact cop.symm)
  next => simp
termination_by b
decreasing_by exact Nat.mod_lt _ hb

private theorem fractionTest (a b J s t : ℕ) (hb : 0 < b) (hJ : 0 < J) (ht : 0 < t)
    (cop : Nat.Coprime s t) :
    (t ≤ J ∧ 4*J^2*(a*t) ≤ 4*J^2*(b*s) + b*t ∧
      4*J^2*(b*s) ≤ 4*J^2*(a*t) + b*t) ↔
    (prefixValue (s,t)).den ≤ J ∧ |(a:ℚ)/b-prefixValue (s,t)| ≤ 1/(4*(J:ℚ)^2) := by
  have den : (prefixValue (s,t)).den = t := by
    simpa [prefixValue] using Rat.den_div_eq_of_coprime (a:=(s:ℤ)) (b:=(t:ℤ))
      (by exact_mod_cast ht) (by simpa using cop)
  rw [den,and_congr_right_iff]
  intro _
  unfold prefixValue
  rw [abs_le]
  have b0 : (0:ℚ) < b := by exact_mod_cast hb
  have t0 : (0:ℚ) < t := by exact_mod_cast ht
  have j0 : (0:ℚ) < J := by exact_mod_cast hJ
  constructor
  · rintro ⟨upper,lower⟩
    have hu : 4*(J:ℚ)^2*(a*t) ≤ 4*(J:ℚ)^2*(b*s)+b*t := by exact_mod_cast upper
    have hl : 4*(J:ℚ)^2*(b*s) ≤ 4*(J:ℚ)^2*(a*t)+b*t := by exact_mod_cast lower
    constructor <;> field_simp <;> nlinarith
  · rintro ⟨lower,upper⟩
    field_simp at lower upper
    constructor
    · exact_mod_cast (show 4*(J:ℚ)^2*(a*t) ≤ 4*(J:ℚ)^2*(b*s)+b*t from by nlinarith)
    · exact_mod_cast (show 4*(J:ℚ)^2*(b*s) ≤ 4*(J:ℚ)^2*(a*t)+b*t from by nlinarith)

private def unitCost (w : ℕ) := 2*w+1+w*(20*w+4)+(13*w+2)

private theorem charges {w : ℕ} (x y : Word w) :
    (x.times y).2 ≤ unitCost w ∧ (x.plus y).2 ≤ unitCost w ∧ (x.atLeast y).2 ≤ unitCost w := by
  have sm := (Word.binaryArithmetic w x y).2.2.2.1
  have mul := (Word.binaryArithmetic w x y).2.2.2.2.2.1
  have cmp := (word_compare x y).2
  unfold unitCost
  omega

private theorem budgetRoom (B : ℕ) : 4*(2^B)^4+(2^B)^2 < 2^(4*B+4) := by
  rw [pow_add, pow_mul']
  have h : 1 ≤ 2^B := Nat.one_le_two_pow
  have h2 : (2^B)^2 ≤ (2^B)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 0 < (2^B)^4 := by positivity
  norm_num
  omega

private theorem acceptSpec (B : ℕ) (a b J scale : Word (4*B+4)) (p : PricePair (4*B+4))
    (ha : a.value ≤ 2^B) (hb : b.value ≤ 2^B) (hj : J.value ≤ 2^B)
    (hs : p.1.value ≤ 2^B) (ht : p.2.value ≤ 2^B) (scaleVal : scale.value=4*J.value^2) :
    let x := 4*J.value^2*(a.value*p.2.value)
    let y := 4*J.value^2*(b.value*p.1.value)
    let margin := b.value*p.2.value
    ((acceptPrice a b J scale p).1=true ↔ p.2.value ≤ J.value ∧ x ≤ y+margin ∧ y ≤ x+margin) ∧
    (acceptPrice a b J scale p).2 ≤ 10*unitCost (4*B+4)+4 := by
  dsimp only
  let w := 4*B+4
  let H := 2^B
  have fits := budgetRoom B
  have pair (x y : ℕ) (hx : x ≤ H) (hy : y ≤ H) : x*y ≤ H^2 := by
    rw [pow_two]; exact Nat.mul_le_mul hx hy
  have scaled (x : ℕ) (hx : x ≤ H^2) : 4*J.value^2*x ≤ 4*H^4 := by
    calc _ ≤ 4*H^2*H^2 := by gcongr
         _ = _ := by ring
  have left := pair _ _ ha ht
  have right := pair _ _ hb hs
  have margin := pair _ _ hb ht
  have l := scaled _ left
  have r := scaled _ right
  change 4*H^4+H^2 < 2^(4*B+4) at fits
  have l0 := decodeProduct a p.2 (by omega)
  have r0 := decodeProduct b p.1 (by omega)
  have m0 := decodeProduct b p.2 (by omega)
  have l1 := decodeProduct scale (a.times p.2).1 (by rw [scaleVal,l0]; omega)
  have r1 := decodeProduct scale (b.times p.1).1 (by rw [scaleVal,r0]; omega)
  rw [scaleVal,l0] at l1
  rw [scaleVal,r0] at r1
  have la := decodeAdd (scale.times (a.times p.2).1).1 (b.times p.2).1 (by rw [l1,m0]; omega)
  have ra := decodeAdd (scale.times (b.times p.1).1).1 (b.times p.2).1 (by rw [r1,m0]; omega)
  constructor
  · simp only [acceptPrice,Bool.and_eq_true,(word_compare _ _).1,decide_eq_true_eq,la,ra,l1,r1,m0,and_assoc]
  · unfold acceptPrice
    dsimp only
    linarith only [(charges a p.2).1,(charges b p.1).1,
      (charges scale (a.times p.2).1).1,(charges scale (b.times p.1).1).1,
      (charges b p.2).1,(charges (scale.times (a.times p.2).1).1 (b.times p.2).1).2.1,
      (charges (scale.times (b.times p.1).1).1 (b.times p.2).1).2.1,
      (charges J p.2).2.2,
      (charges (((scale.times (b.times p.1).1).1).plus (b.times p.2).1).1 (scale.times (a.times p.2).1).1).2.2,
      (charges (((scale.times (a.times p.2).1).1).plus (b.times p.2).1).1 (scale.times (b.times p.1).1).1).2.2]

private theorem chooseSpec {w : ℕ} (a b J scale : Word w) (ps : List (PricePair w)) (target : ℚ)
    (good : ∀ v ∈ ps, (acceptPrice a b J scale v).1=true ↔ prefixValue (prefixNumbers v)=target)
    (work : ∀ v ∈ ps, (acceptPrice a b J scale v).2 ≤ 10*unitCost w+4) :
    ((choosePrice a b J scale ps).1.map (prefixValue ∘ prefixNumbers) =
      if target ∈ ps.map (prefixValue ∘ prefixNumbers) then some target else none) ∧
    (choosePrice a b J scale ps).2 ≤ 1+ps.length*(10*unitCost w+6) := by
  induction ps with
  | nil => simp [choosePrice]
  | cons v vs ih =>
    obtain ⟨found,c⟩ := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
      (fun p hp => work p (List.mem_cons_of_mem _ hp))
    have check := good v List.mem_cons_self
    have cost := work v List.mem_cons_self
    cases bit : (acceptPrice a b J scale v).1 with
    | true =>
      have eq := check.mp bit
      simp [choosePrice,bit,eq,Function.comp_def,Nat.add_mul]
      omega
    | false =>
      have ne : target ≠ prefixValue (prefixNumbers v) := fun eq => by
        have := check.mpr eq.symm; simp [bit] at this
      constructor
      · simp only [choosePrice,bit,Bool.false_eq_true,ite_false,List.map_cons,List.mem_cons,
          Function.comp_apply,ne,false_or,found]
      · simp only [choosePrice,bit,Bool.false_eq_true,ite_false,List.length_cons,Nat.add_mul,one_mul]
        omega

theorem binaryPriceDecoder : BinaryPriceDecoder := by
  intro B w one four a b J oneVal fourVal ha hb hj bp p hd near
  have room := budgetRoom B
  let H := 2^B
  have hpos : 1 ≤ H := Nat.one_le_two_pow
  have hsq : J.value^2 ≤ H^2 := Nat.pow_le_pow_left hj _
  have h24 : H^2 ≤ H^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change 4*H^4+H^2 < 2^w at room
  have boundD : 2*b.value ≤ 2^w := by change b.value ≤ H at hb; nlinarith
  let sq := J.times J
  let scale := four.times sq.1
  have s1 : sq.1.value = J.value^2 := by
    rw [pow_two]; exact decodeProduct _ _ (by rw [← pow_two]; omega)
  have s2 : scale.1.value = 4*J.value^2 := by
    change (four.times sq.1).1.value = _
    rw [decodeProduct _ _ (by rw [fourVal,s1]; omega),fourVal,s1]
  let fuel := 2*w+1
  let ps := wordPrefixes one fuel a b
  obtain ⟨keys,build⟩ := binaryPricePrefixes w one a b oneVal bp boundD
  change ps.1.map prefixNumbers = _ at keys
  have inList (v) (hv : v ∈ ps.1) : prefixNumbers v ∈ pricePrefixes a.value b.value :=
    keys ▸ List.mem_map_of_mem hv
  have jp := p.den_pos.trans_le hd
  have realNear (q : ℚ) (h : |(a.value:ℚ)/b.value-q| ≤ 1/(4*(J.value:ℚ)^2)) :
      |(a.value:ℝ)/b.value-q| ≤ 1/(4*(J.value:ℝ)^2) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hh; exact hh
  have unique := (exactPriceReconstruction J.value ((a.value:ℝ)/b.value) p hd (realNear _ near)).2
  have tests (v) (hv : v ∈ ps.1) := by
    obtain ⟨s,t,u,_⟩ := prefixBounds _ _ bp _ (inList v hv)
    exact acceptSpec B a b J scale.1 v ha hb hj (s.trans ha) (u.trans hb) s2
  have accepted (v) (hv : v ∈ ps.1) : (acceptPrice a b J scale.1 v).1=true ↔
      prefixValue (prefixNumbers v) = p := by
    have ht := (prefixBounds _ _ bp _ (inList v hv)).2.1
    have test := (tests v hv).1.trans (fractionTest _ _ _ _ _ bp jp ht (reduced _ _ bp _ (inList v hv)))
    refine test.trans ⟨fun h => unique _ h.1 (realNear _ h.2),fun eq => ?_⟩
    change (prefixValue (prefixNumbers v)).den ≤ J.value ∧
      |(a.value:ℚ)/b.value-prefixValue (prefixNumbers v)| ≤ 1/(4*(J.value:ℚ)^2)
    rw [eq]; exact ⟨hd,near⟩
  have contains : p ∈ ps.1.map (prefixValue ∘ prefixNumbers) := by
    rw [← List.map_map,keys]
    obtain ⟨k,eq⟩ := (exactPriceReconstruction J.value ((a.value:ℝ)/b.value) p hd (realNear _ near)).1
    exact eq ▸ convergentMem _ _ bp k
  obtain ⟨found,work⟩ := chooseSpec a b J scale.1 ps.1 p accepted (fun v hv => (tests v hv).2)
  rw [if_pos contains] at found
  have len : ps.1.length ≤ fuel := by
    have h := congrArg List.length keys
    simp only [List.length_map] at h
    rw [h]
    have bound := (priceDecoderCorrect a.value b.value J.value bp).1
    have width := Nat.size_le.mpr (word_bound b)
    dsimp only [fuel]; omega
  change _ ∧ sq.2 + scale.2 + ps.2 + (choosePrice a b J scale.1 ps.1).2 + 2 ≤ _
  refine ⟨found,?_⟩
  have cost1 := (charges J J).1
  have cost2 := (charges four sq.1).1
  change sq.2 ≤ unitCost w at cost1
  change scale.2 ≤ unitCost w at cost2
  change ps.2 ≤ 1+fuel*prefixStageCost w fuel at build
  have cap := work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
  change _ ≤ 4+2*unitCost w+fuel*(prefixStageCost w fuel+10*unitCost w+6)
  rw [Nat.mul_add,Nat.mul_add]
  nlinarith

#print axioms binaryPriceDecoder
end RestlessMatchings.CorrectedPricing
