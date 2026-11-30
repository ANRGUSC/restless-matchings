import Statements.RedrawRuntimeBits
import Proofs.RedrawRuntime
import Mathlib.Tactic.Linarith
import Statements.Implementation.RedrawRuntimeBits

namespace RestlessMatchings.RedrawRuntime.Binary

#print axioms cutoffDigitCost

private theorem until_eq (a b : Word) (f : ℕ) (u v : Word)
    (h : Halts a b u v) (early : (search a b f u v).1 < f) :
    scanToCutoff a b u v h = search a b f u v := by
  induction f generalizing u v with
  | zero => omega
  | succ f ih =>
    rw [scanToCutoff.eq_def]
    by_cases yes : (leDigits u v true).1 = true
    · simp [search,yes]
    · simp only [search,if_neg yes] at early
      have next := ih (mul a u).1 (mul b v).1 (advances yes h) (by omega)
      simp [search,yes,next]

theorem learnerCutoffRuntime : LearnerCutoffRuntime learnerCutoff := by
  intro a b t hab ht
  let B := max a.length b.length
  let W := t.length+2*B
  let f := 1+value b*value t
  let u := mul a t
  have eq := until_eq a b f u.1 b ⟨_,initial_early a b t hab ht⟩ (initial_early a b t hab ht)
  have am : a.length ≤ B := le_max_left _ _
  have bm : b.length ≤ B := le_max_right _ _
  obtain ⟨uv,uw,uc⟩ := mul_spec a t
  have uw' : u.1.length ≤ W := by dsimp [W,u]; omega
  have bw' : b.length ≤ W := by dsimp [W]; omega
  obtain ⟨age,budget⟩ := cutoffDigitCost a b u.1 b f B W am bm uw' bw'
  have v_eq : value u.1 = value t*value a := uv.trans (Nat.mul_comm _ _)
  rw [v_eq] at age
  change _ = (executableCutoff _ _ _).1 at age
  have ⟨pos,_,tail,first,analytic,_⟩ := cutoffAndEmpiricalEncoding.1 _ _ _ hab ht
  dsimp only [learnerCutoff]
  rw [eq]
  refine ⟨age,age ▸ pos,age ▸ tail,age ▸ first,age ▸ analytic,?_⟩
  have overhead : u.2 ≤ 1+B*(t.length+2*B+3) :=
    uc.trans (Nat.add_le_add_left (Nat.mul_le_mul am (by omega)) 1)
  change u.2+_+1 ≤ 3+B*(t.length+2*B+3)+_*(5+(2*B+3)*(W+2*B*(_+1)+4))
  omega

#print axioms learnerCutoffRuntime
end RestlessMatchings.RedrawRuntime.Binary
