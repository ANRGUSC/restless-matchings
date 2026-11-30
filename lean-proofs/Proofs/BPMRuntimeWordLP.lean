import Statements.BPMRuntimeWordLP
import Proofs.BPMRuntimeExtraction
import Proofs.CostedLPBridge

namespace RestlessMatchings.Planning.BPMRuntime
open CorrectedPricing

theorem answerUnit {s d} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (q : ℚ)
    (out : PriceAnswer m q) (charge : 0 ≤ q) (age : ∀ t, 1 ≤ m.age t)
    (reward : ∀ i, m.reward i ≤ 1) : 0 ≤ out.x none ∧ out.x none ≤ 1 := by
  obtain ⟨feas,least⟩ := CostedLP.priceOutput m q out.correct
  have lo := feas none
  have hi := least 1 (fun _ => 0) (by
    intro k
    cases k with
    | none => norm_num [LocalLP.row]
    | some it =>
      obtain ⟨i,t⟩ := it
      simp [LocalLP.row]
      have ht : (1:ℝ) ≤ m.age t := by exact_mod_cast age t
      have hr : (m.reward i:ℝ) ≤ 1 := by exact_mod_cast reward i
      have hq : (0:ℝ) ≤ q := by exact_mod_cast charge
      linarith)
  refine ⟨?_,by exact_mod_cast hi⟩
  simpa [LocalLP.row] using lo

theorem positivePair_spec {q : ℚ} {B w : ℕ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (fit : q.den ≤ 2^B) (room : B < w) :
    let out := positivePair (w:=w) q
    0<out.2.value ∧ out.1.value ≤ out.2.value ∧ out.2.value ≤ 2^B ∧
      prefixValue (prefixNumbers out) = q := by
  intro out
  have cast : (q.num.natAbs:ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)
  have le : q.num.natAbs ≤ q.den := by
    rw [← q.num_div_den, div_le_one (Nat.cast_pos.mpr q.den_pos)] at h₁
    have small : q.num ≤ (q.den:ℤ) := by exact_mod_cast h₁
    omega
  have bits := Nat.pow_lt_pow_right (by decide : 1<2) room
  have num := fromNat_exact ((le.trans fit).trans_lt bits)
  have den := fromNat_exact (fit.trans_lt bits)
  change 0<(Word.ofNat w q.den).value ∧ (Word.ofNat w q.num.natAbs).value ≤ (Word.ofNat w q.den).value ∧
    (Word.ofNat w q.den).value ≤ 2^B ∧ ((Word.ofNat w q.num.natAbs).value:ℚ)/(Word.ofNat w q.den).value = q
  rw [num,den]
  refine ⟨q.den_pos,le,fit,?_⟩
  rw [← Int.cast_natCast,cast,Rat.num_div_den]

theorem edgeAnswerWordSpec {e w B cap K : ℕ} {s d : Fin e → ℕ}
    {m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))}
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (m j) c)
    (charge : Fin e → PricePair w → ℕ) (grid : Word w)
    (age : ∀ j t, 1 ≤ (m j).age t) (reward : ∀ j i, (m j).reward i ≤ 1) (bw : B < w)
    (size : ∀ j (a : Word w), a.value ≤ 2*cap →
      (priceAnswerValue solve j ((a.value:ℚ)/grid.value)).den ≤ 2^B)
    (cost : ∀ j (a : Word w), a.value ≤ 2*cap → charge j (a,grid) ≤ K) :
    WordSolverSpec B cap K grid (edgeAnswerWords solve charge) (priceAnswerValue solve) := by
  intro j a live
  let c : ℚ := (a.value:ℚ)/grid.value
  let x := priceAnswerValue solve j c
  have unit : 0 ≤ x ∧ x ≤ 1 := answerUnit _ (max c 0) (solve j _ (le_max_right _ _))
    (le_max_right _ _) (age j) (reward j)
  obtain ⟨pos,unit',fits,value⟩ := positivePair_spec unit.1 unit.2 (size j a live) bw
  exact ⟨pos,unit',fits,value,cost j a live⟩

#print axioms edgeAnswerWordSpec
end RestlessMatchings.Planning.BPMRuntime
