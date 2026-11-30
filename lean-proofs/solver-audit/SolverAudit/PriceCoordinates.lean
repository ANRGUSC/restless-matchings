import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

namespace RestlessMatchings.NativeSolver

def priceCols (s : ℕ) : Option (Fin s) ≃ Fin (Fintype.card (Option (Fin s))) :=
  (finSuccEquiv s).symm.trans (finCongr (by simp))

def priceRows (s D : ℕ) : Option (Fin s × Fin D) ≃ Fin (Fintype.card (Option (Fin s × Fin D))) :=
  (finProdFinEquiv.optionCongr.trans (finSuccEquiv (s*D)).symm).trans
    (finCongr (by simp [Fintype.card_prod]))

end RestlessMatchings.NativeSolver
