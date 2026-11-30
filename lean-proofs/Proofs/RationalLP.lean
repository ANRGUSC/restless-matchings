import Statements.RedrawFit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.RedrawFit
open scoped BigOperators
noncomputable section
namespace Elimination

/-- Affine rational inequality in n variables, with a separate objective coordinate. -/
structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  slope : ℚ
  const : ℚ
  deriving DecidableEq

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def ev (r : Row n) (x : Fin n → K) (t : K) : K :=
  (∑ j, (r.coeff j : K)*x j) + (r.slope:K)*t + (r.const:K)

def sat (A : Finset (Row n)) (x : Fin n → K) (t : K) : Prop := ∀ r ∈ A, ev r x t ≤ 0

def drop (r : Row (n+1)) : Row n := ⟨fun j => r.coeff j.succ,r.slope,r.const⟩

def diff (r s : Row n) : Row n := ⟨fun j => r.coeff j-s.coeff j,r.slope-s.slope,r.const-s.const⟩

def bound (r : Row (n+1)) : Row n :=
  let k := -(r.coeff 0)⁻¹
  ⟨fun j => k*r.coeff j.succ,k*r.slope,k*r.const⟩

theorem ev_cons (r : Row (n+1)) (v : K) (x : Fin n → K) (t : K) :
    ev r (Fin.cons v x) t = (r.coeff 0:K)*v + ev (drop r) x t := by
  simp only [ev,drop,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem ev_diff (r s : Row n) (x : Fin n → K) (t : K) :
    ev (diff r s) x t = ev r x t-ev s x t := by
  simp only [ev,diff,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem ev_bound (r : Row (n+1)) (x : Fin n → K) (t : K) :
    ev (bound r) x t = -ev (drop r) x t / (r.coeff 0:K) := by
  simp only [ev,bound,drop,Rat.cast_mul,Rat.cast_neg,Rat.cast_inv,mul_assoc,← Finset.mul_sum]
  ring

def lo (A : Finset (Row (n+1))) := A.filter fun r => r.coeff 0 < 0
def hi (A : Finset (Row (n+1))) := A.filter fun r => 0 < r.coeff 0
def flat (A : Finset (Row (n+1))) := A.filter fun r => r.coeff 0 = 0

def project (A : Finset (Row (n+1))) : Finset (Row n) :=
  (flat A).image drop ∪ ((lo A) ×ˢ (hi A)).image (fun p => diff (bound p.1) (bound p.2))

private theorem between {I J : Type} (L : Finset I) (U : Finset J)
    (f : I → K) (g : J → K) (h : ∀ i ∈ L, ∀ j ∈ U, f i ≤ g j) :
    ∃ v : K, (∀ i ∈ L, f i ≤ v) ∧ ∀ j ∈ U, v ≤ g j := by
  by_cases hn : L.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image L f hn
    exact ⟨f i,hm,h i hi⟩
  · by_cases hu : U.Nonempty
    · obtain ⟨j,hj,hm⟩ := Finset.exists_min_image U g hu
      exact ⟨g j,fun i hi => False.elim (hn ⟨i,hi⟩),hm⟩
    · exact ⟨0,fun i hi => False.elim (hn ⟨i,hi⟩),fun j hj => False.elim (hu ⟨j,hj⟩)⟩

private theorem row_hi (r : Row (n+1)) (v : K) (x : Fin n → K) (t : K) (h : 0 < r.coeff 0) :
    ev r (Fin.cons v x) t ≤ 0 ↔ v ≤ ev (bound r) x t := by
  have h' : (0:K) < r.coeff 0 := by exact_mod_cast h
  rw [ev_cons,ev_bound,le_div_iff₀ h']
  constructor <;> intro hh <;> linarith only [hh]

private theorem row_lo (r : Row (n+1)) (v : K) (x : Fin n → K) (t : K) (h : r.coeff 0 < 0) :
    ev r (Fin.cons v x) t ≤ 0 ↔ ev (bound r) x t ≤ v := by
  have h' : (r.coeff 0:K) < 0 := by exact_mod_cast h
  rw [ev_cons,ev_bound,div_le_iff_of_neg h']
  constructor <;> intro hh <;> linarith only [hh]

theorem project_iff (A : Finset (Row (n+1))) (x : Fin n → K) (t : K) :
    sat (project A) x t ↔ ∃ v : K, sat A (Fin.cons v x) t := by
  constructor
  · intro hh
    have compare (i) (hi' : i ∈ lo A) (j) (hj : j ∈ hi A) :
        ev (bound i) x t ≤ ev (bound j) x t := by
      have hx := hh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun p : Row (n+1) × Row (n+1) => diff (bound p.1) (bound p.2))
        (show (i,j) ∈ (lo A) ×ˢ (hi A) from Finset.mem_product.mpr ⟨hi',hj⟩)))
      change ev (diff (bound i) (bound j)) x t ≤ 0 at hx
      rw [ev_diff] at hx
      exact sub_nonpos.mp hx
    obtain ⟨v,lb,ub⟩ := between (lo A) (hi A) _ _ compare
    refine ⟨v,fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with h|h|h
    · exact (row_lo _ _ _ _ h).mpr (lb _ (Finset.mem_filter.mpr ⟨hr,h⟩))
    · have hz := hh _ (Finset.mem_union_left _ (Finset.mem_image_of_mem drop
        (show r ∈ flat A from Finset.mem_filter.mpr ⟨hr,h⟩)))
      simpa [ev_cons,h] using hz
    · exact (row_hi _ _ _ _ h).mpr (ub _ (Finset.mem_filter.mpr ⟨hr,h⟩))
  · rintro ⟨v,hv⟩ s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hmem,hzero⟩ := Finset.mem_filter.mp hr
      simpa [ev_cons,hzero] using hv r hmem
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hi',hj⟩ := Finset.mem_product.mp hij
      obtain ⟨hmi,hli⟩ := Finset.mem_filter.mp hi'
      obtain ⟨hmj,hhj⟩ := Finset.mem_filter.mp hj
      change ev (diff (bound i) (bound j)) x t ≤ 0
      rw [ev_diff]
      exact sub_nonpos.mpr (((row_lo _ _ _ _ hli).mp (hv i hmi)).trans ((row_hi _ _ _ _ hhj).mp (hv j hmj)))

def eliminate : (n : ℕ) → Finset (Row n) → Finset (Row 0)
  | 0, A => A
  | n+1, A => eliminate n (project A)

theorem eliminate_iff (A : Finset (Row n)) (t : K) :
    sat (eliminate n A) (Fin.elim0 : Fin 0 → K) t ↔ ∃ x, sat A x t := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨_,h⟩,fun ⟨x,h⟩ => (Subsingleton.elim x Fin.elim0) ▸ h⟩
  | succ n ih =>
    change sat (eliminate n (project A)) _ t ↔ _
    rw [ih]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨v,hv⟩ := (project_iff A x t).mp hx
      exact ⟨_,hv⟩
    · rintro ⟨x,hx⟩
      refine ⟨Fin.tail x,(project_iff A _ t).mpr ⟨x 0,?_⟩⟩
      simpa using hx

private theorem scalar_lo (r : Row 0) (t : K) (h : r.slope < 0) :
    ev r Fin.elim0 t ≤ 0 ↔ (-(r.const:K)/(r.slope:K)) ≤ t := by
  have h' : (r.slope:K) < 0 := by exact_mod_cast h
  rw [div_le_iff_of_neg h']
  simp only [ev,Finset.sum_of_isEmpty,zero_add]
  constructor <;> intro hh <;> linarith only [hh]

private theorem scalar_opt (A : Finset (Row 0)) (feas : ∃ t : ℝ, sat A Fin.elim0 t)
    (lower : ∃ L : ℝ, ∀ t, sat A Fin.elim0 t → L ≤ t) :
    ∃ q : ℚ, sat A Fin.elim0 q ∧ ∀ t : ℝ, sat A Fin.elim0 t → (q:ℝ) ≤ t := by
  classical
  obtain ⟨t₀,ht₀⟩ := feas
  obtain ⟨L,hL⟩ := lower
  let inds := A.filter fun r => r.slope < 0
  let root := fun r : Row 0 => -r.const/r.slope
  have downward (r : Row 0) (hr : r ∈ A) (hn : 0 ≤ r.slope) (t : ℝ) (h : t ≤ t₀) :
      ev r Fin.elim0 t ≤ 0 := by
    have hs := ht₀ r hr
    simp only [ev,Finset.sum_of_isEmpty,zero_add] at hs ⊢
    have hp : (0:ℝ) ≤ r.slope := by exact_mod_cast hn
    linarith only [hs,mul_le_mul_of_nonneg_left h hp]
  have nonempty : inds.Nonempty := by
    by_contra hh
    let small := min t₀ (L-1)
    have hs : sat A Fin.elim0 small := by
      intro r hr
      apply downward r hr _ _ (min_le_left _ _)
      exact le_of_not_gt (fun h => hh ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩⟩)
    have := hL small hs
    linarith only [this,min_le_right t₀ (L-1)]
  obtain ⟨r,hr,worst⟩ := Finset.exists_max_image inds root nonempty
  obtain ⟨hrA,hrneg⟩ := Finset.mem_filter.mp hr
  have rootCast (i : Row 0) : ((root i:ℚ):ℝ) = -(i.const:ℝ)/(i.slope:ℝ) := by
    simp only [root,Rat.cast_neg,Rat.cast_div]
  have minimal (t : ℝ) (ht : sat A Fin.elim0 t) : ((root r:ℚ):ℝ) ≤ t := by
    rw [rootCast]; exact (scalar_lo r t hrneg).mp (ht r hrA)
  refine ⟨root r,?_,minimal⟩
  intro s hs
  by_cases hneg : s.slope < 0
  · exact (scalar_lo _ _ hneg).mpr (by simpa [root] using worst s (Finset.mem_filter.mpr ⟨hs,hneg⟩))
  · have h := downward s hs (le_of_not_gt hneg) _ (minimal t₀ ht₀)
    simp only [ev,Finset.sum_of_isEmpty,zero_add] at h ⊢
    exact_mod_cast h

def dot (w : Fin n → ℚ) (x : Fin n → K) := ∑ j, (w j:K)*x j

private def constraints {R : Type} [Fintype R] (a : R → Fin n → ℚ) (b : R → ℚ)
    (c : Fin n → ℚ) : Finset (Row n) :=
  insert ⟨c,-1,0⟩ (Finset.univ.image (fun i => ⟨a i,0,-b i⟩))

private theorem sat_constraints {R : Type} [Fintype R] (a : R → Fin n → ℚ)
    (b : R → ℚ) (c : Fin n → ℚ) (x : Fin n → K) (t : K) :
    sat (constraints a b c) x t ↔ (∀ i, dot (a i) x ≤ (b i:K)) ∧ dot c x ≤ t := by
  classical
  constructor
  · intro h
    constructor
    · intro i
      have hh := h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun i : R => (⟨a i,0,-b i⟩ : Row n)) (Finset.mem_univ i)))
      simpa [ev,dot,sub_eq_add_neg] using hh
    · have hh := h _ (Finset.mem_insert_self _ _)
      simpa [ev,dot,sub_eq_add_neg] using hh
  · rintro ⟨h,hc⟩ r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · simpa [ev,dot,sub_eq_add_neg] using hc
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      simpa [ev,dot,sub_eq_add_neg] using h i

private theorem cast_dot (w x : Fin n → ℚ) :
    dot w (fun j => (x j : ℝ)) = (dot w x : ℚ) := by
  simp only [dot,Rat.cast_id]
  exact_mod_cast (rfl : (∑ i, w i*x i) = ∑ i, w i*x i)

theorem optimum_fin {R : Type} [Fintype R] (a : R → Fin n → ℚ) (b : R → ℚ) (c : Fin n → ℚ)
    (feas : ∃ x : Fin n → ℝ, ∀ i, dot (a i) x ≤ (b i:ℝ))
    (lb : ∃ L : ℝ, ∀ x : Fin n → ℝ, (∀ i, dot (a i) x ≤ (b i:ℝ)) → L ≤ dot c x) :
    ∃ x : Fin n → ℚ, (∀ i, dot (a i) (fun j => (x j:ℝ)) ≤ (b i:ℝ)) ∧
      ∀ y : Fin n → ℝ, (∀ i, dot (a i) y ≤ (b i:ℝ)) → dot c (fun j => (x j:ℝ)) ≤ dot c y := by
  let A := constraints a b c
  let B := eliminate n A
  obtain ⟨x₀,hx₀⟩ := feas
  obtain ⟨L,hL⟩ := lb
  have feas' : sat B Fin.elim0 (dot c x₀) := (eliminate_iff A _).mpr
    ⟨x₀,(sat_constraints _ _ _ _ _).mpr ⟨hx₀,le_rfl⟩⟩
  have low' (t : ℝ) (ht : sat B Fin.elim0 t) : L ≤ t := by
    obtain ⟨y,hy⟩ := (eliminate_iff A _).mp ht
    obtain ⟨hfeas,hcost⟩ := (sat_constraints _ _ _ _ _).mp hy
    exact (hL y hfeas).trans hcost
  obtain ⟨q,hq,best⟩ := scalar_opt B ⟨_,feas'⟩ ⟨L,low'⟩
  obtain ⟨x,hx⟩ := (eliminate_iff A q).mp hq
  obtain ⟨hfx,hcx⟩ := (sat_constraints _ _ _ _ _).mp hx
  refine ⟨x,fun i => ?_,fun y hy => ?_⟩
  · rw [cast_dot]
    exact_mod_cast hfx i
  · rw [cast_dot]
    have hq' : ((dot c x:ℚ):ℝ) ≤ q := by exact_mod_cast hcx
    exact hq'.trans (best _ ((eliminate_iff A _).mpr
      ⟨y,(sat_constraints _ _ _ _ _).mpr ⟨hy,le_rfl⟩⟩))

end Elimination

/-- A finite rational LP with a real feasible point and bounded objective has
a rational minimizer among all real feasible points. Exact elimination is
used here to prove attainment, without a bound on its running time. -/
theorem rationalLPOptima : RationalLPOptima := by
  classical
  intro V R _ _ a b c
  dsimp only
  intro feas lb
  let h := Fintype.equivFin V
  let w := fun (u : V → ℚ) (j : Fin (Fintype.card V)) => u (h.symm j)
  have move (u : V → ℚ) (z : Fin (Fintype.card V) → ℝ) :
      Elimination.dot (w u) z = ∑ j, (u j:ℝ)*z (h j) := by
    simpa only [Elimination.dot,w,Equiv.symm_apply_apply] using
      (h.sum_comp (fun j => (w u j:ℝ)*z j)).symm
  have lift (u : V → ℚ) (y : V → ℝ) :
      Elimination.dot (w u) (fun j => y (h.symm j)) = ∑ j, (u j:ℝ)*y j := by
    rw [move]; simp
  obtain ⟨x,hx⟩ := feas
  obtain ⟨L,hL⟩ := lb
  obtain ⟨z,hz,hopt⟩ := Elimination.optimum_fin (fun i => w (a i)) b (w c)
    ⟨fun j => x (h.symm j),fun i => (lift _ _).trans_le (hx i)⟩
    ⟨L,fun y hy => (hL (fun j => y (h j)) (fun i => (move _ _).symm.trans_le (hy i))).trans_eq
      (move _ _).symm⟩
  refine ⟨fun j => z (h j),fun i => (move _ _).symm.trans_le (hz i),fun y hy => ?_⟩
  exact (move _ _).symm.trans_le ((hopt (fun j => y (h.symm j))
    (fun i => (lift _ _).trans_le (hy i))).trans_eq (lift c y))

#print axioms rationalLPOptima
end
end RestlessMatchings.RedrawFit
