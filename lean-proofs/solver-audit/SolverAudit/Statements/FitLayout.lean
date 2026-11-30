import Mathlib.Logic.Equiv.Fin.Basic
import Statements.RedrawLP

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

end RestlessMatchings.NativeSolver
