import Statements.RedrawLP
import Mathlib.Logic.Equiv.Fin.Basic

namespace RestlessMatchings.NativeSolver
open RedrawFit

/-- The native LP's two coordinate enumerations use finite sums and products. -/
def fitCols (s : ℕ) : Var (Fin s) ≃ Fin (Fintype.card (Var (Fin s))) :=
  ((finTwoEquiv.symm.sumCongr ((Equiv.refl _).sumCongr finProdFinEquiv)).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [Var,Fintype.card_sum,Fintype.card_prod])))

def fitRows (s : ℕ) : Row (Fin s) ≃ Fin (Fintype.card (Row (Fin s))) :=
  ((Equiv.refl _).sumCongr
    ((((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv).sumCongr
      (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [Row,Fintype.card_sum,Fintype.card_prod])))

theorem fitColRank (s : ℕ) (v : Var (Fin s)) : (fitCols s v).val = match v with
    | .inl b => b.toNat
    | .inr (.inl j) => 2+j.val
    | .inr (.inr (i,j)) => 2+s+i.val*s+j.val := by
  rcases v with b | (j | ⟨i,j⟩)
  · cases b <;> rfl
  · rfl
  · change 2+(s+(j.val+s*i.val)) = _
    ring

theorem fitRowRank (s : ℕ) (r : Row (Fin s)) : (fitRows s r).val = match r with
    | .inl k => k.val
    | .inr (.inl (b,i)) => 4+b.toNat*s+i.val
    | .inr (.inr (k,i,j)) => 4+2*s+k.val*(s*s)+i.val*s+j.val := by
  rcases r with k | (⟨b,i⟩ | ⟨k,i,j⟩)
  · rfl
  · have tag : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
    change 4+(i.val+s*(finTwoEquiv.symm b).val) = _
    rw [tag]
    ring
  · change 4+(2*s+((j.val+s*i.val)+(s*s)*k.val)) = _
    ring

end RestlessMatchings.NativeSolver
