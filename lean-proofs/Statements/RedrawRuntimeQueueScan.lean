import Statements.MainRegret
import Mathlib.Logic.Equiv.Fin.Basic

namespace RestlessMatchings.RedrawRegret

/-- A clearing pass scans the edge flags in their fixed numbered order. -/
def queueOrder (m n : ℕ) : List (MainRegret.Edge m n) :=
  (List.finRange (m*n)).map finProdFinEquiv.symm

theorem queueOrder_mem {m n} (e : MainRegret.Edge m n) : e ∈ queueOrder m n :=
  List.mem_map.mpr ⟨finProdFinEquiv e,by simp,finProdFinEquiv.symm_apply_apply e⟩

def firstFlag {E : Type} (flag : E → Bool) : List E → Option E
  | [] => none
  | e::tail => if flag e then some e else firstFlag flag tail

theorem firstFlag_hit {E : Type} (flag : E → Bool) (order : List E)
    (live : ∃ e ∈ order, flag e = true) : ∃ e, firstFlag flag order = some e ∧ flag e = true := by
  induction order with
  | nil => simp at live
  | cons e es ih =>
    by_cases onHead : flag e = true
    · exact ⟨e,by simp [firstFlag,onHead],onHead⟩
    · obtain ⟨j,hj,good⟩ := live
      have mem : j ∈ es := (List.mem_cons.mp hj).resolve_left (by rintro rfl; exact onHead good)
      simpa [firstFlag,onHead] using ih ⟨j,mem,good⟩

end RestlessMatchings.RedrawRegret
