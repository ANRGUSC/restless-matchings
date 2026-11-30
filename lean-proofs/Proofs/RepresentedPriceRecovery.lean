import Statements.RepresentedPriceRecovery
import Proofs.OccupationPrice
import Proofs.EdgeOccupationBasis
import Proofs.CorrectedPricingCell
import Proofs.CorrectedPricingEncoding

namespace RestlessMatchings.CorrectedPricing
open Matrix LocalPlanner Planning Planning.BPM
open scoped BigOperators
noncomputable section

private theorem clearScaled {q : ℚ} {z : ℕ} (h : q.den ∣ z) :
    ∃ a : ℤ, (a:ℚ) = z*q := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(k:ℤ)*q.num,?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

theorem representedPriceRecovery : RepresentedPriceRecovery := by
  classical
  intro n e Δ M S D _ _ _ _ K ch P reward H rows rewards inc degree
  let m := M.map (Int.cast : ℤ → ℝ)
  dsimp only
  intro p w hp balance minimal
  let price := endpointPrice m p
  let d := max 1 (Finset.univ.sup (fun j => Fintype.card (S j)+1))
  let coeff := fun j => clearedOccupation (K j).age (P j)
  let A := max 1 (Finset.univ.sup (fun j => Finset.univ.sup (fun i => Finset.univ.sup
    (fun k => ((coeff j) i k).natAbs))))
  let R := ∏ j, ∏ i, (reward j i).den
  let J := (n*(R*((d*A)^d)^e*(1+Δ)))^n
  have powPos : 0 < d*A := Nat.mul_pos (by dsimp only [d]; omega) (by dsimp only [A]; omega)
  have bdim (j) : Fintype.card (S j)+1 ≤ d :=
    (Finset.le_sup (f:=fun h => Fintype.card (S h)+1) (Finset.mem_univ j)).trans (le_max_right _ _)
  have attr (j i k) : ((coeff j) i k).natAbs ≤ A := by
    apply le_trans _ (le_max_right _ _)
    exact ((Finset.le_sup (f:=fun l => ((coeff j) i l).natAbs) (Finset.mem_univ k)).trans
      (Finset.le_sup (f:=fun h => Finset.univ.sup (fun l => ((coeff j) h l).natAbs)) (Finset.mem_univ i))).trans
      (Finset.le_sup (f:=fun g => Finset.univ.sup (fun h => Finset.univ.sup (fun l =>
        ((coeff g) h l).natAbs))) (Finset.mem_univ j))
  have cpos (j) : 0 ≤ price j := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (show 0 ≤ (M i j:ℝ) by exact_mod_cast (inc i j).1) (hp i)
  let I := fun j => S j × D j
  let r := fun j (u : I j) => reward j u.1
  have edge (j) : ∃ (x : I j → ℚ) (b : ℕ), 0 < b ∧ b ≤ (d*A)^d ∧
      (∀ u, (x u).den ∣ b) ∧
      (0 ≤ (∑ u, (x u:ℝ)) ∧ (∑ u, (x u:ℝ)) ≤ 1) ∧
      w j = (∑ u, (r j u:ℝ)*(x u:ℝ)) - price j * ∑ u, (x u:ℝ) := by
    let pp := fun i t k => (P j i t k:ℝ)
    have value := (occupationPriceEquality K ch H j (price j) (w j) (cpos _) (minimal _)).1
    have preq : pp = fun i t k => plannerEntry (K j) i ((K j).age t) k :=
      funext fun i => funext fun t => funext fun k => rows j i t k
    rw [← preq] at value
    obtain ⟨y,x,hx,opt,mass,leone,k,row,col,hk,_,det,cap,den⟩ :=
      edgeOccupationBasis (S j) (D j) (K j).age (P j) (K j).reward (price j) A
        (K j).age_pos (attr j)
    let b := ((coeff j).submatrix row col).det.natAbs
    have kd := hk.trans (bdim j)
    have hb : b ≤ (d*A)^d := cap.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ kd) k).trans
      (Nat.pow_le_pow_right powPos kd))
    have sMass : (∑ u : I j, (x u.1 u.2:ℝ)) = playMass y := by
      simp only [I,Fintype.sum_prod_type,playMass,hx]
    have sReward : (∑ u : I j, (r j u:ℝ)*(x u.1 u.2:ℝ)) = rewardRate (K j).reward y := by
      simp only [r,I,Fintype.sum_prod_type,rewardRate,rewards,hx]
    refine ⟨fun u => x u.1 u.2,b,Int.natAbs_pos.mpr det,hb,fun u => den u.1 u.2,?_,?_⟩
    · rw [sMass]; exact ⟨mass,leone⟩
    · rw [sReward,sMass,opt]; exact value.symm
  choose x b bpos bcap coord slope act using edge
  have denom (j) (u : I j) : (r j u).den ∣ R :=
    (Finset.dvd_prod_of_mem (fun i => (reward j i).den) (Finset.mem_univ u.1)).trans
      (Finset.dvd_prod_of_mem (fun g => ∏ i, (reward g i).den) (Finset.mem_univ j))
  let Z := R*∏ j, b j
  have zpos : 0 < Z := Nat.mul_pos (Finset.prod_pos fun j _ => Finset.prod_pos fun i _ =>
    (reward j i).den_pos) (Finset.prod_pos fun j _ => bpos j)
  have common := (activeCellEncoding e n Δ d A R b I r x bcap denom coord).1
  choose s hs using fun j => clearScaled (common j).1
  choose a ha using fun j => clearScaled (common j).2
  have realS (j) : (s j:ℝ) = (Z:ℝ)*∑ u, (x j u:ℝ) := by exact_mod_cast hs j
  have realA (j) : (a j:ℝ) = (Z:ℝ)*∑ u, (r j u:ℝ)*(x j u:ℝ) := by exact_mod_cast ha j
  have slopes (j) : 0 ≤ s j ∧ s j ≤ (Z:ℤ) := by
    constructor
    · exact_mod_cast (show (0:ℝ) ≤ s j by rw [realS]; exact mul_nonneg (Nat.cast_nonneg _) (slope j).1)
    · exact_mod_cast (show (s j:ℝ) ≤ Z by rw [realS]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (slope j).2)
  have active (j) : w j = ((a j:ℝ)-(s j:ℝ)*price j)/Z := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr zpos.ne')).mpr
    rw [realA,realS,act]
    ring
  let F := fun j => excessValue (K j).age (fun i t k => (P j i t k:ℝ)) (K j).reward
  have evaluated (j) : F j (price j) = w j := by
    dsimp only [F]
    simp_rw [rows]
    exact (occupationPriceEquality K ch H j (price j) (w j) (cpos _) (minimal _)).1
  have bal (i) : p i = localBudget m F p i := by
    change p i = ∑ j, m i j*F j (price j)
    simp_rw [evaluated]; exact balance _
  have cert := activeCellPriceRecovery n e Z Δ M a s F p zpos inc degree slopes bal
    (fun j => (evaluated j).trans (active j))
  have bprod : (∏ j, b j) ≤ ((d*A)^d)^e := by
    simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun j _ => bcap j)
  have big : (n*(Z*(1+Δ)))^n ≤ J := Nat.pow_le_pow_left (Nat.mul_le_mul_left n
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bprod))) n
  intro i
  obtain ⟨q,hq,hd,_⟩ := cert i
  have hJ : q.den ≤ J := hd.trans big
  exact ⟨q,hq,hJ,fun x close => exactPriceReconstruction J x q hJ (hq.symm ▸ close)⟩

#print axioms representedPriceRecovery
end
end RestlessMatchings.CorrectedPricing
