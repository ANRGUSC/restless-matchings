import Statements.CCM
import Proofs.Regret
import Proofs.Horizon
import Proofs.Planning

namespace RestlessMatchings.CCM
open Planning Prediction

theorem finiteRegret : FiniteRegret := by
  intro Z A Ω p sp v initial law good _ fit sq after exploration T C q H Λ β B δ ht hH hΛ hβ hB hr hg hs he hq hevent hfail
  let L := T-C*(q+1)
  have nonneg (π : Z → A) (n : ℕ) : ∀ z, 0 ≤ blockReward p π n z := by
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      have h := (p.next z (π z)).mono (fun _ => 0) _ ih
      rw [(p.next z (π z)).constant] at h
      exact add_nonneg (hr z (π z)).1 h
  have bridge := Horizon.biasBridge (horizonModel p) v sp.gain B sp.bias sp.upper hs T initial
  have cap := Horizon.biasBridge (horizonModel p) v H 0 (fun _ => 0)
    (fun z a => by simpa [Horizon.backup, horizonModel, Law.constant] using (hr z a).2)
    (fun _ _ => by simp) T initial
  apply Regret.regretDecomposition Ω law good T C q H Λ β B δ sp.gain _ _ ht hH hΛ hβ hB hg bridge
  · simpa using cap
  · intro x
    exact add_nonneg (he x) (nonneg (sq x).select L (after x))
  · intro x hx
    obtain ⟨hp',hq'⟩ := hevent x hx
    have step := transfer p (fit x) sp (sq x) _ B hs (hq x) hp' hq' L (after x)
    change (L:ℝ)*sp.gain - 2*(L:ℝ)*H*(Λ+Λ^2)*β-B ≤
      exploration x + blockReward p (sq x).select L (after x)
    linarith [he x]
  · exact hfail

#print axioms finiteRegret
end RestlessMatchings.CCM
