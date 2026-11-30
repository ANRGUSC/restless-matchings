import Statements.CorrectedPricingBasis
import Proofs.CorrectedPricing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators

private theorem stepOnSupport {n : ℕ} (x v : Fin n → ℝ)
    (hx : 0 ≤ x) (supported : ∀ i, x i = 0 → v i = 0) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ x-t • v ∧
      ((∃ i, 0 < v i) → ∃ j, 0 < x j ∧ (x-t • v) j = 0) := by
  classical
  let S := Finset.univ.filter (fun i => 0 < v i)
  by_cases hS : S.Nonempty
  · obtain ⟨k,hk,minimum⟩ := S.exists_min_image (fun i => x i/v i) hS
    have hvk : 0 < v k := (Finset.mem_filter.mp hk).2
    have hxk : 0 < x k := lt_of_le_of_ne (hx k) (fun eq => hvk.ne' (supported k eq.symm))
    let t := x k/v k
    have ht : 0 < t := div_pos hxk hvk
    refine ⟨t,ht,?_,fun _ => ⟨k,hxk,?_⟩⟩
    · intro i
      change 0 ≤ x i - t*v i
      by_cases pos : 0 < v i
      · exact sub_nonneg.mpr ((le_div_iff₀ pos).mp (minimum i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)))
      · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt pos)).trans (hx i))
    · change x k - x k / v k * v k = 0
      rw [div_mul_cancel₀ _ hvk.ne',sub_self]
  · refine ⟨1,one_pos,?_,?_⟩
    · intro i
      have nv : v i ≤ 0 := le_of_not_gt (fun h => hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      simpa using (sub_nonneg.mpr (nv.trans (hx i)))
    · rintro ⟨i,hi⟩
      exact False.elim (hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)

theorem minimumSupportColumns : MinimumSupportColumns := by
  classical
  intro m n A b c att
  constructor
  · have can : ∃ k : ℕ, ∃ x, standardOptimal A b c x ∧ (positiveCoordinates x).card = k := by
      obtain ⟨x,hx⟩ := att; exact ⟨_,x,hx,rfl⟩
    obtain ⟨x,hx,hk⟩ := Nat.find_spec can
    exact ⟨x,hx,fun y hy => hk.trans_le (Nat.find_min' can ⟨y,hy,rfl⟩)⟩
  · intro x hx minimum
    have exclude (v : Fin n → ℝ) (kernel : A *ᵥ v = 0)
        (sup : ∀ i, x i = 0 → v i = 0) (pos : ∃ i, 0 < v i) : False := by
      obtain ⟨t,ht,feas,cut⟩ := stepOnSupport x v hx.1 sup
      obtain ⟨u,hu,back,_⟩ := stepOnSupport x (-v) hx.1 (fun i hi => by simp [sup i hi])
      have preserve (r : ℝ) : A *ᵥ (x-r • v) = b := by simp [Matrix.mulVec_sub,Matrix.mulVec_smul,kernel,hx.2.1]
      have cost (r : ℝ) : c ⬝ᵥ (x-r • v) = c ⬝ᵥ x - r*(c ⬝ᵥ v) := by
        simp [dotProduct_sub,dotProduct_smul]
      have back' : 0 ≤ x-(-u) • v := by simpa using back
      have f := hx.2.2 _ feas (preserve t)
      have g := hx.2.2 _ back' (preserve (-u))
      rw [cost] at f g
      have neutral : c ⬝ᵥ v = 0 := by
        rcases lt_trichotomy (c ⬝ᵥ v) 0 with h|h|h
        · nlinarith [mul_neg_of_pos_of_neg hu h]
        · exact h
        · nlinarith [mul_pos ht h]
      let y := x-t • v
      have yo : standardOptimal A b c y :=
        ⟨feas,preserve t,fun z hz he => by simpa [y,cost,neutral] using hx.2.2 z hz he⟩
      have sub : positiveCoordinates y ⊆ positiveCoordinates x := by
        intro j hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,lt_of_le_of_ne (hx.1 j) ?_⟩
        intro eq
        have := (Finset.mem_filter.mp hj).2
        simp [y,eq.symm,sup j eq.symm] at this
      obtain ⟨j,hxj,hyj⟩ := cut pos
      have removed : positiveCoordinates y ≠ positiveCoordinates x := by
        intro eq
        have hmem : j ∈ positiveCoordinates x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxj⟩
        rw [← eq] at hmem
        have left : 0 < y j := (Finset.mem_filter.mp hmem).2
        exact left.ne' hyj
      exact (Nat.not_lt_of_ge (minimum y yo)) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,removed⟩))
    apply Fintype.linearIndependent_iff.mpr
    intro w lin i
    let v : Fin n → ℝ := fun j => if h : j ∈ positiveCoordinates x then w ⟨j,h⟩ else 0
    have sup (j) (zero : x j = 0) : v j = 0 := by
      simp [v,positiveCoordinates,zero]
    have ker : A *ᵥ v = 0 := by
      funext j
      have line := congrFun lin j
      change (∑ k, A j k * v k) = 0
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col] at line
      rw [← Finset.sum_subset (Finset.subset_univ (positiveCoordinates x))
        (fun k _ hk => by simp [v,hk])]
      rw [Finset.sum_subtype (positiveCoordinates x) (p:=fun k => k ∈ positiveCoordinates x)
        (F:=inferInstance) (fun _ => Iff.rfl)]
      simpa [v,mul_comm] using line
    by_contra hne
    have vi : v i = w i := by simp [v,i.property]
    rcases lt_or_gt_of_ne hne with h|h
    · apply exclude (-v) (by rw [Matrix.mulVec_neg,ker,neg_zero]) (fun j h => by simp [sup j h])
      exact ⟨i,by simpa [vi] using h⟩
    · exact exclude v ker sup ⟨i,vi.symm ▸ h⟩

#print axioms minimumSupportColumns

theorem optimalBasicMinor : OptimalBasicMinor := by
  classical
  intro m n B A b c bound
  dsimp only
  intro att
  let a := A.map (Int.cast : ℤ → ℝ)
  obtain ⟨⟨x,hx,least⟩,indep⟩ := minimumSupportColumns m n a (fun i => (b i:ℝ)) c att
  let S := positiveCoordinates x
  let k := Fintype.card S
  let equiv := (Fintype.equivFin S).symm
  let col : Fin k ↪ Fin n := equiv.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let C := a.submatrix id col
  have cols : LinearIndependent ℝ C.col := (indep x hx least).comp _ equiv.injective
  have rk : Module.finrank ℝ (Submodule.span ℝ (Set.range C.row)) = k := by
    rw [← C.rank_eq_finrank_span_row,C.rank_eq_finrank_span_cols,finrank_span_eq_card cols,Fintype.card_fin]
  have chooseRows := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range C.row)
  rw [rk] at chooseRows
  obtain ⟨rows,fromRows,_,rowInd⟩ := chooseRows
  choose ri hri using fromRows
  have inj : Function.Injective ri := by
    intro i j he
    exact rowInd.injective (by rw [← hri i,← hri j,he])
  let row : Fin k ↪ Fin m := ⟨ri,inj⟩
  let D := A.submatrix row col
  have rowIndependent : LinearIndependent ℝ (D.map (Int.cast : ℤ → ℝ)).row := by
    convert rowInd using 1
    exact funext fun i => hri i
  have nonzero : D.det ≠ 0 := by
    have unit := Matrix.linearIndependent_rows_iff_isUnit.mp rowIndependent
    have ne := ((D.map (Int.cast : ℤ → ℝ)).isUnit_iff_isUnit_det.mp unit).ne_zero
    rwa [← Int.cast_det,Int.cast_ne_zero] at ne
  have dBound (i j) : (D i j).natAbs ≤ B := bound _ _
  have eq : D.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => x (col j)) = fun i => (b (row i):ℝ) := by
    funext i
    have oi := congrFun hx.2.1 (row i)
    change ∑ j, (A (row i) j:ℝ)*x j = _ at oi
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => ?_)] at oi
    · rw [Finset.sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl)] at oi
      exact (equiv.sum_comp (fun j : S => (A (row i) j:ℝ)*x j)).trans oi
    · have : x j = 0 := le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hx.1 j)
      simp [this]
  obtain ⟨dCap,hbasis⟩ := integerPriceSystem k B D (fun i => b (row i)) dBound nonzero
  choose q qx qd _ using hbasis _ eq
  let sol (j : Fin n) : ℚ := if h : j ∈ S then q (equiv.symm ⟨j,h⟩) else 0
  have realSol (j) : (sol j:ℝ) = x j := by
    dsimp only [sol]
    split
    next h =>
      rw [qx]
      change x (equiv (equiv.symm ⟨j,h⟩)).val = x j
      rw [Equiv.apply_symm_apply]
    next h =>
      exact (Rat.cast_zero).trans (le_antisymm (le_of_not_gt (fun pos => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩))) (hx.1 j)).symm
  refine ⟨sol,(funext realSol).symm ▸ hx,k,row,col,?_,?_,nonzero,dCap,?_,?_⟩
  · simpa using Fintype.card_le_of_injective row row.injective
  · simpa using Fintype.card_le_of_injective col col.injective
  · intro j
    dsimp only [sol]; split
    next h => exact qd _
    next => simp
  · intro j
    have h : 0 < sol j ↔ 0 < x j := by rw [← realSol j]; exact_mod_cast Iff.rfl
    rw [h]
    constructor
    · intro h
      let v : S := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      refine ⟨equiv.symm v,?_⟩
      change (equiv (equiv.symm v)).val = j
      rw [Equiv.apply_symm_apply]
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_filter.mp (equiv i).property).2

#print axioms optimalBasicMinor

private theorem clearCoeff_eq {z : ℕ} {q : ℚ} (h : q.den ∣ z) :
    (clearCoeff z q : ℝ) = z*(q:ℝ) := by
  obtain ⟨k,rfl⟩ := h
  have hdiv : (q.den*k)/q.den = k := Nat.mul_div_cancel_left k q.pos
  rw [clearCoeff,hdiv]
  push_cast
  rw [Rat.cast_def q]
  field_simp

theorem boundedRationalProgram : BoundedRationalProgram := by
  classical
  intro m n B A b c
  dsimp only
  intro size feasible bounded
  let a := A.map (Rat.cast : ℚ → ℝ)
  let rhs := fun i => (b i:ℝ)
  let U : Matrix (Fin m) (Fin n) ℤ := fun i j => clearCoeff (rowDen A b i) (A i j)
  let v := fun i => clearCoeff (rowDen A b i) (b i)
  have pos i : 0 < rowDen A b i :=
    Nat.mul_pos (b i).pos (Finset.prod_pos fun j _ => (A i j).pos)
  have scaleVec (x : Fin n → ℝ) :
      U.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (v i:ℝ)) ↔ a *ᵥ x = rhs := by
    have coeff (i j) : ((U i j:ℤ):ℝ) = (rowDen A b i:ℝ)*(A i j:ℝ) :=
      clearCoeff_eq ((Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
        (dvd_mul_left _ (b i).den))
    have right (i) : (v i:ℝ) = (rowDen A b i:ℝ)*(b i:ℝ) := clearCoeff_eq (dvd_mul_right _ _)
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    change (∑ j, ((U i j:ℤ):ℝ)*x j) = (v i:ℝ) ↔ (∑ j, (A i j:ℝ)*x j) = (b i:ℝ)
    simp_rw [coeff,mul_assoc,← Finset.mul_sum,right]
    exact mul_right_inj' (Nat.cast_ne_zero.mpr (pos i).ne')
  have opt (x : Fin n → ℝ) : standardOptimal (U.map (Int.cast : ℤ → ℝ)) (fun i => (v i:ℝ)) c x ↔
      standardOptimal a rhs c x := by
    simp only [standardOptimal,scaleVec]
  obtain ⟨upper,hub⟩ := bounded
  let X := Set.Icc (0 : Fin n → ℝ) upper ∩ {x | a *ᵥ x = rhs}
  have mem (x : Fin n → ℝ) : x ∈ X ↔ 0 ≤ x ∧ a *ᵥ x = rhs :=
    ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hub x h.1 h.2⟩,h.2⟩⟩
  have compact : IsCompact X := by
    apply isCompact_Icc.inter_right
    apply isClosed_eq _ continuous_const
    apply continuous_pi
    intro i
    change Continuous fun x : Fin n → ℝ => ∑ j, a i j * x j
    fun_prop
  obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn
    (by obtain ⟨x,hx⟩ := feasible; exact ⟨x,(mem x).mpr hx⟩)
    (f:=fun x => c ⬝ᵥ x) (by unfold dotProduct; fun_prop)
  have zo : standardOptimal a rhs c z := ⟨((mem z).mp hz).1,((mem z).mp hz).2,
    fun x hp he => hmin ((mem x).mpr ⟨hp,he⟩)⟩
  obtain ⟨x,hx,cert⟩ := optimalBasicMinor m n B U v c size ⟨z,(opt z).mpr zo⟩
  exact ⟨x,(opt _).mp hx,cert⟩

theorem correctedPricingBasis : CorrectedPricingBasis :=
  ⟨minimumSupportColumns,optimalBasicMinor,boundedRationalProgram⟩

#print axioms boundedRationalProgram
#print axioms correctedPricingBasis
end RestlessMatchings.CorrectedPricing
