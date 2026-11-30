import Statements.EdgeOccupationBasis
import Proofs.OccupationEncoding
import Proofs.CorrectedPricingBasis

namespace RestlessMatchings.LocalPlanner
open Matrix CorrectedPricing
open scoped BigOperators

theorem edgeOccupationBasis : EdgeOccupationBasis := by
  classical
  intro S D _ _ _ age P r price B positive entry
  let M := occupationMatrix age P
  let p := fun i t j => (P i t j:ℝ)
  let er := Fintype.equivFin (Option S)
  let ec := Fintype.equivFin (Option (S×D))
  let m := Fintype.card (Option S)
  let n := Fintype.card (Option (S×D))
  let A : Matrix (Fin m) (Fin n) ℚ := fun i j => M (er.symm i) (ec.symm j)
  let b : Fin m → ℚ := fun i => occupationRhs (er.symm i)
  let c : Fin n → ℝ := fun j => occupationCost r price (ec.symm j)
  let U : Matrix (Fin m) (Fin n) ℤ := fun i j => clearCoeff (rowDen A b i) (A i j)
  have clear (i j) : U i j = clearedOccupation age P (er.symm i) (ec.symm j) := by
    have prodEq := ec.symm.prod_comp (fun t => (M (er.symm i) t).den)
    simp only [U,clearedOccupation,rowDen,b,A,M] at *
    rw [prodEq]
  have bound i j : (U i j).natAbs ≤ B := (clear i j) ▸ entry _ _
  let feasible := fun x : Option (S×D) → ℝ => 0 ≤ x ∧ M.map (Rat.cast : ℚ → ℝ) *ᵥ x =
    (fun i => (occupationRhs i:ℝ))
  obtain ⟨idle,box,values⟩ := occupationEncoding S D age P r price positive
  have rowEq (x : Fin n → ℝ) (i : Option S) :
      (M.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j => x (ec j))) i =
      (A.map (Rat.cast : ℚ → ℝ) *ᵥ x) (er i) := by
    change (∑ j, (M i j:ℝ)*x (ec j)) = ∑ j, (M (er.symm (er i)) (ec.symm j):ℝ)*x j
    rw [Equiv.symm_apply_apply]
    simpa only [Equiv.symm_apply_apply] using
      ec.sum_comp (fun j => (M i (ec.symm j):ℝ)*x j)
  have valid (x : Fin n → ℝ) : feasible (fun j => x (ec j)) ↔
      0 ≤ x ∧ A.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i => (b i:ℝ) := by
    constructor
    · rintro ⟨hpos,eq⟩
      refine ⟨fun j => ?_,funext fun i => ?_⟩
      · have hj : (0:ℝ) ≤ x (ec (ec.symm j)) := hpos (ec.symm j)
        change (0:ℝ) ≤ x j
        simpa only [Equiv.apply_symm_apply] using hj
      · have h := congrFun eq (er.symm i)
        rw [rowEq,Equiv.apply_symm_apply] at h
        exact h
    · rintro ⟨hpos,eq⟩
      refine ⟨fun j => hpos _, funext fun i => ?_⟩
      simpa [rowEq,b] using congrFun eq (er i)
  have unpull (x : Option (S×D) → ℝ) : (fun j => x (ec.symm (ec j))) = x :=
    funext fun _ => congrArg x (ec.symm_apply_apply _)
  have has : ∃ x, 0 ≤ x ∧ A.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i => (b i:ℝ) := by
    obtain ⟨x,hx⟩ := idle
    refine ⟨fun j => x (ec.symm j),(valid _).mp ?_⟩
    rwa [unpull]
  have bounded : ∃ bound : Fin n → ℝ, ∀ x, 0 ≤ x →
      A.map (Rat.cast : ℚ → ℝ) *ᵥ x = (fun i => (b i:ℝ)) → x ≤ bound := by
    refine ⟨fun _ => 1,fun x hx he j => ?_⟩
    simpa only [Equiv.apply_symm_apply] using box _ ((valid x).mpr ⟨hx,he⟩) (ec.symm j)
  obtain ⟨x,optimal,k,row,col,hkm,hkn,hn,cap,den,_⟩ :=
    boundedRationalProgram m n B A b c bound has bounded
  let z := fun j : Option (S×D) => (x (ec j):ℝ)
  have ok : feasible z := (valid _).mpr ⟨optimal.1,optimal.2.1⟩
  obtain ⟨time,flow⟩ := (occupationEquations age P z).mp ok.2
  have slack : 0 ≤ z none := ok.1 none
  let y : Occupation age p := ⟨fun i t => z (some (i,t)),fun _ _ => ok.1 _,
    by linarith only [time,slack],flow⟩
  let f (v : Occupation age p) := rewardRate r v - price*playMass v
  have cost (v : Fin n → ℝ) : occupationCost r price ⬝ᵥ (fun j => v (ec j)) = c ⬝ᵥ v := by
    simpa [dotProduct,c] using ec.sum_comp (fun j => c j * v j)
  have value : occupationCost r price ⬝ᵥ z = -f y := by
    rw [occupationObjective]
    dsimp only [f,rewardRate,playMass,y]
    ring
  have best (u : Occupation age p) : f u ≤ f y := by
    obtain ⟨u',good,target⟩ := (values (f u)).mpr ⟨u,rfl⟩
    let uf := fun j => u' (ec.symm j)
    have eqf : (fun j => uf (ec j)) = u' := unpull u'
    have feasible' := (valid uf).mp (eqf.symm ▸ good)
    have h := optimal.2.2 uf feasible'.1 feasible'.2
    rw [← cost,← cost uf] at h
    change occupationCost r price ⬝ᵥ z ≤ _ at h
    rw [value,eqf,target] at h
    linarith
  have reaches : f y = excessValue age p r price := by
    apply le_antisymm
    · exact le_csSup ⟨f y, by rintro _ ⟨u,rfl⟩; exact best u⟩ ⟨y,rfl⟩
    · exact csSup_le ⟨f y,y,rfl⟩ (by rintro _ ⟨u,rfl⟩; exact best u)
  have mass : playMass y ≤ 1 := by
    refine le_trans ?_ y.time
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro t _
    exact le_mul_of_one_le_left (y.nonneg i t) (by exact_mod_cast positive t)
  let row' := row.trans er.symm.toEmbedding
  let col' := col.trans ec.symm.toEmbedding
  have minor : U.submatrix row col = (clearedOccupation age P).submatrix row' col' :=
    Matrix.ext fun i j => clear _ _
  refine ⟨y,fun i t => x (ec (some (i,t))),fun _ _ => rfl,reaches,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ => y.nonneg i t)),mass,
    k,row',col',by simpa [m] using hkm,by simpa [n] using hkn,?_,?_,?_⟩
  · simpa only [←minor] using hn
  · simpa only [←minor] using cap
  · intro i t
    simpa only [←minor] using den (ec (some (i,t)))

#print axioms edgeOccupationBasis
end RestlessMatchings.LocalPlanner
