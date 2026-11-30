import Statements.RedrawRuntimeFitTape
import Proofs.RedrawRuntime
import Proofs.RedrawLP
import Proofs.CoverSearch

namespace RestlessMatchings.RedrawRuntime
open RedrawFit RedrawRegret

private theorem negDigits (a : ℚ) : scalarDigits (-a) = scalarDigits a := by
  simp [scalarDigits]

private theorem empiricalDigits {s n T : ℕ} [NeZero s] (hn : 0 < n)
    (x : Fin s) (ys : Estimation.Steps (Fin s) (executableCover n T).1) (i j : Fin s) :
    scalarDigits (uniformEmpirical x _ ys i j) ≤ 3 + 2*(s+Nat.clog 2 (2*T)) := by
  let q := (executableCover n T).1
  let a := uniformEmpirical x q ys i j
  obtain ⟨u,v,hv,hu,hmax,eq⟩ := cutoffAndEmpiricalEncoding.2 (Fin s) x q ys i j
  change a = _ at eq
  simp only [Fintype.card_fin] at hmax
  have divint : Rat.divInt (u:ℤ) (v:ℤ) = a := by simp [eq,Rat.divInt_eq_div]
  have hdvd : a.den ∣ v := by
    have h := Rat.den_dvd (u:ℤ) (v:ℤ)
    rw [divint] at h
    exact_mod_cast h
  have unit : a ≤ 1 := by
    rw [eq,div_le_one (Nat.cast_pos.mpr hv)]; exact_mod_cast hu
  have pos : 0 ≤ a := by rw [eq]; positivity
  have num_le : a.num.natAbs ≤ a.den := by
    have cast : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr pos)
    rw [← a.num_div_den,div_le_one (Nat.cast_pos.mpr a.den_pos)] at unit
    have intle : a.num ≤ (a.den:ℤ) := by exact_mod_cast unit
    omega
  have hq : q ≤ 2^(Nat.clog 2 (2*T)) := (coverSearchCorrect n T hn).2.2.1
  have upper : v ≤ 2^(s+Nat.clog 2 (2*T)) := by
    apply hmax.trans
    apply max_le
    · exact hq.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have den : a.den ≤ 2^(s+Nat.clog 2 (2*T)) := (Nat.le_of_dvd hv hdvd).trans upper
  have mono : Monotone Nat.log2 := by
    intro x y h
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) h
  have logden := mono den
  have lognum := mono (num_le.trans den)
  simp only [Nat.log2_two_pow] at lognum logden
  change 3 + a.num.natAbs.log2 + a.den.log2 ≤ _
  omega

private theorem total_le (xs : List ℚ) (b : ℕ) (h : ∀ x ∈ xs, scalarDigits x ≤ b) :
    tapeDigits xs ≤ xs.length*b := by
  induction xs with
  | nil => simp [tapeDigits]
  | cons a xs ih =>
    have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have head := h a List.mem_cons_self
    simp only [tapeDigits,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem fittingInputTapeSize : FittingInputTapeSize := by
  intro s n T _ ρ p₀ hn
  dsimp only
  intro x ys rows cols
  let data := uniformEmpirical x (executableCover n T).1 ys
  let tape := fitTape ρ p₀ data rows cols
  let b := fitScalarBudget s T ρ p₀
  have len : tape.length = (3*s^2+2*s+4)*(s^2+s+2)+(3*s^2+2*s+4)+(s^2+s+2) := by
    simp [tape,fitTape,List.length_flatten,Function.comp_def,List.map_ofFn]
    ring
  have low : 6 ≤ b := by dsimp only [b,fitScalarBudget]; omega
  have bound : ∀ v ∈ tape, scalarDigits v ≤ b := by
    intro a ha
    simp only [tape,fitTape,List.mem_append,List.mem_flatten,List.mem_ofFn] at ha
    rcases ha with ((⟨l,⟨i,rfl⟩,hl⟩ | ⟨i,rfl⟩) | ⟨j,rfl⟩)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      let r := rows.symm i
      let v := cols.symm j
      have coef := (coefficientEncoding data ρ p₀ r).1 v
      change scalarDigits ((row data ρ p₀ r).1 v) ≤ b
      simp only [Finset.mem_insert,Finset.mem_singleton] at coef
      apply le_trans _ low
      rcases coef with h|h|h|h|h <;> rw [h] <;> decide
    · let r := rows.symm i
      change scalarDigits ((row data ρ p₀ r).2) ≤ b
      rcases (coefficientEncoding data ρ p₀ r).2 with simple|⟨j,k,sign⟩
      · simp only [Finset.mem_insert,Finset.mem_singleton] at simple
        rcases simple with h|h|h|h|h <;> rw [h]
        · exact (by decide : scalarDigits 0 ≤ 6).trans low
        · exact (by decide : scalarDigits 1 ≤ 6).trans low
        · exact (by decide : scalarDigits (-1) ≤ 6).trans low
        · dsimp only [b,fitScalarBudget]; omega
        · rw [negDigits]; dsimp only [b,fitScalarBudget]; omega
      · have h := empiricalDigits hn x ys j k
        change scalarDigits (data j k) ≤ _ at h
        rcases sign with e|e <;> rw [e] <;> try rw [negDigits]
        all_goals dsimp only [b,fitScalarBudget]; omega
    · dsimp only [Function.comp_apply,CostedLP.minimize]
      split <;> apply le_trans _ low <;> decide
  exact ⟨len,bound,(total_le tape b bound).trans_eq (congrArg (· * b) len)⟩

#print axioms fittingInputTapeSize
end RestlessMatchings.RedrawRuntime
