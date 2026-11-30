import Statements.RedrawLP
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Statements.Implementation.RedrawLP

namespace RestlessMatchings.RedrawFit
open scoped BigOperators
variable {S : Type} [Fintype S] [DecidableEq S]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem redrawLP : RedrawLP := by
  intro S _ _ _ K _ _ _ data ρ p₀ t ω
  refine ⟨slice data ρ p₀ t ω,?_,?_,?_⟩
  · constructor
    · rintro ⟨reg,best⟩
      obtain ⟨u,fu⟩ := (slice data ρ p₀ t ω _).mp ⟨reg,le_rfl⟩
      refine ⟨u,fu,fun y fy => ?_⟩
      have witness := (slice data ρ p₀ (y theta) (fun j => y (weight j)) (y radius)).mpr
        ⟨fun i j => y (error i j), coordinates y ▸ fy⟩
      exact (best _ _ witness.1).trans witness.2
    · rintro ⟨u,fu,minimal⟩
      refine ⟨((slice data ρ p₀ t ω _).mpr ⟨u,fu⟩).1,fun t' ω' reg => ?_⟩
      obtain ⟨w,fw⟩ := (slice data ρ p₀ t' ω' _).mp ⟨reg,le_rfl⟩
      exact minimal _ fw
  · simp [Var,Fintype.card_sum,Fintype.card_prod]
    ring
  · simp [Row,Fintype.card_sum,Fintype.card_prod]
    ring

#print axioms redrawLP

private theorem kernelEntry (t : ℝ) (π : S → ℝ) (i j : S) :
    redrawKernel t π i j = entry t (fun k => (1-t)*π k) i j := by
  by_cases h : i=j <;> simp [redrawKernel,entry,Matrix.one_apply,h]

theorem redrawParameterization : RedrawParameterization := by
  intro S _ _ _ data ρ p₀ hρ t ω
  have hρ' : (ρ:ℝ) < 1 := by exact_mod_cast hρ
  constructor
  · rintro ⟨ht,htρ,hw,hs,hp⟩
    have den : 0 < 1-t := sub_pos.mpr (htρ.trans_lt hρ')
    let π := fun j => ω j / (1-t)
    have factor (j : S) : ω j = (1-t)*π j := by dsimp [π]; field_simp
    have eqw : ω = fun j => (1-t)*π j := funext factor
    refine ⟨π,ht,htρ,fun j => div_nonneg (hw j) den.le,?_,factor,?_,?_⟩
    · dsimp [π]
      simp only [div_eq_mul_inv,← Finset.sum_mul,hs,mul_inv_cancel₀ den.ne']
    · intro i j
      simpa only [kernelEntry,← eqw] using hp i j
    · intro i
      simp [rowTV,finiteRowTV,kernelEntry,← eqw]
  · rintro ⟨π,ht,htρ,hπ,hπs,factor,hp,_⟩
    have eqw : ω = fun j => (1-t)*π j := funext factor
    refine ⟨ht,htρ,fun j => ?_,?_,fun i j => ?_⟩
    · rw [factor]
      exact mul_nonneg (sub_nonneg.mpr (htρ.trans hρ'.le)) (hπ j)
    · rw [eqw,← Finset.mul_sum,hπs,mul_one]
    · simpa only [kernelEntry,← eqw] using hp i j

#print axioms redrawParameterization

/-- Building the fitting LP introduces no large rational coefficients. The
matrix coefficients belong to five integers. A right-hand side is an input
number (possibly negated), zero, or a signed unit. -/
theorem coefficientEncoding (data : S → S → ℚ) (ρ p₀ : ℚ) (r : Row S) :
    (∀ j, (row data ρ p₀ r).1 j ∈ ({-2,-1,0,1,2} : Finset ℚ)) ∧
    ((row data ρ p₀ r).2 ∈ ({0,1,-1,ρ,-p₀} : Finset ℚ) ∨
      ∃ i j, (row data ρ p₀ r).2 = data i j ∨ (row data ρ p₀ r).2 = -(data i j)) := by
  have weights (v : Var S) : (∑ j, basis (weight j)) v =
      (match v with | .inr (.inl _) => (1:ℚ) | _ => 0) := by
    rcases v with t | (i | ⟨i,j⟩) <;> simp [Finset.sum_apply,basis,weight]
  have errors (i : S) (v : Var S) : (∑ j, basis (error i j)) v =
      (match v with | .inr (.inr (k,_)) => (if k=i then (1:ℚ) else 0) | _ => 0) := by
    rcases v with t | (k | ⟨k,l⟩)
    · simp [Finset.sum_apply,basis,error]
    · simp [Finset.sum_apply,basis,error]
    · by_cases hk : k=i <;> simp [Finset.sum_apply,basis,error,Prod.ext_iff,hk]
  constructor
  · intro v
    rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
    · fin_cases k <;> rcases v with tag | (l | ⟨l,m⟩) <;>
        simp [row,weights,basis,theta] <;> split <;> norm_num
    · cases tag <;> rcases v with tag | (l | ⟨l,m⟩) <;>
        simp [row,errors,basis,radius,weight] <;> split <;> norm_num <;> tauto
    · fin_cases k <;> by_cases eq : i=j <;>
        rcases v with tag | (l | ⟨l,m⟩) <;> simp [row,cell,basis,weight,theta,error,eq] <;>
        repeat' split <;> norm_num <;> tauto
  · rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
    · fin_cases k <;> simp [row]
    · cases tag <;> simp [row]
    · fin_cases k
      · simp [row]
      · right; exact ⟨i,j,Or.inl rfl⟩
      · right; exact ⟨i,j,Or.inr rfl⟩

#print axioms coefficientEncoding
end RestlessMatchings.RedrawFit
