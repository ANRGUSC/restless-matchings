import SolverAudit.LearnerRuntime
import SolverAudit.LearnerQueue
import SolverAudit.InitialLabels
import SolverAudit.LearnerReplay
import SolverAudit.Statements.LearnerStart

namespace RestlessMatchings.NativeSolver
open MainRegret RedrawRegret RedrawFit RedrawRuntime Prediction Planning BPM BPMRuntime Polynomial
open OAI.ExactQuantumFactoring.BitStackProgram

theorem edgeKey_injective {m n} : Function.Injective (@edgeKey m n) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · simpa only [edgeKey,RedrawRuntime.Binary.bitval] using congrArg (fun e => RedrawRuntime.Binary.value e.1) h
  · simpa only [edgeKey,RedrawRuntime.Binary.bitval] using congrArg (fun e => RedrawRuntime.Binary.value e.2) h

variable {m n D T : ℕ} {g : Binary.Engine} {calls : g.Calls} {s : MainRegret.Edge m n → ℕ} {ρ p₀ : ℚ}
  {fit : ∀ e, Fit (Fin (s e+1)) ρ p₀} {r : ∀ e, Fin (s e+1) → ℚ}
  {hr : ∀ e, UnitTest (fun i => (r e i:ℝ))}
  {plan : PriorityPlan s fit r hr D T (fun e => nativeLearnerPrice g calls (fit e) (r e) (hr e))}

theorem sourceShape (m n S R T : ℕ) (g : Binary.Engine) (ρ p₀ : ℚ) (h0 : 0≤ρ) (h1 : ρ<1) (ht : 0<T) :
    let x := learnerInputSize m n S R T ρ p₀
    let H := deploymentHeight g x
    let W := deploymentWidth g x
    m*n ≤ H ∧ m+n ≤ H ∧ S ≤ H ∧ H < W ∧ W=(slotWidthPolynomial g).eval x ∧
      H=(finalSizePolynomial g).eval x := by
  intro x H W
  obtain ⟨vertices,edges,_,states,_,_,_⟩ := learnerLayoutBound m n S R T g.B g.E ρ p₀ h0 h1 ht
  have le : (learnerLayoutPolynomial g.B g.E).eval x ≤ H := by
    simp [H,deploymentHeight,Binary.finalQuerySize]; omega
  refine ⟨edges.trans le,vertices.trans le,states.trans le,?_,?_,?_⟩
  · dsimp only [W,deploymentWidth,Binary.PriceLayout.finalWidth,H]; omega
  · simp [W,deploymentWidth,deploymentHeight,slotWidthPolynomial,finalSizePolynomial,Polynomial.eval_comp,
      Binary.PriceLayout.finalWidth,stateWidth]
  · simp [H,deploymentHeight,finalSizePolynomial,Polynomial.eval_comp]

theorem startMemory [NeZero m] [NeZero n] (hmn : m ≤ n) (S R : ℕ) (h0 : 0≤ρ) (h1 : ρ<1) (ht : 0<T)
    (hs : ∀ e, s e+1≤S) (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let x := learnerInputSize m n S R T ρ p₀
    ∀ i : DeploymentAt g calls s fit r hr plan x, StartMemory hmn x hist i ∧
      labelBootTicks x g hist+queueBootTicks x i ≤
        (Binary.InitialLabels.initPolynomial (slotWidthPolynomial g)+queueStartPolynomial g).eval x := by
  intro x i
  let H := deploymentHeight g x
  let W := deploymentWidth g x
  obtain ⟨edges,verts,states,hi,word,level⟩ := sourceShape m n S R T g ρ p₀ h0 h1 ht
  change m+n ≤ H at verts
  change H < W at hi
  change W=(slotWidthPolynomial g).eval x at word
  change H=(finalSizePolynomial g).eval x at level
  have room : S≤2^W := states.trans (hi.trans Nat.lt_two_pow_self).le
  have width (e : MainRegret.Edge m n) : (edgeKey e).1.length≤W ∧ (edgeKey e).2.length≤W := by
    have bits {k} (j : Fin k) : j.val.bits.length ≤ k := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (j.isLt.trans Nat.lt_two_pow_self)
    obtain ⟨a,b⟩ := e
    change a.val.bits.length ≤ W ∧ b.val.bits.length ≤ W
    exact ⟨(bits a).trans ((Nat.le_add_right m n).trans (verts.trans hi.le)), 
      (bits b).trans ((Nat.le_add_left n m).trans (verts.trans hi.le))⟩
  have registers := Binary.InitialLabels.initialRegisters hmn S R T ht ρ p₀ s hs hist plan.policy.price W room
    edgeKey width (slotWidthPolynomial g) word.le
  have queue := i.queueExecution H hmn edges (fun e => (Nat.le_succ _).trans ((hs e).trans states))
    edgeKey edgeKey_injective width
  have queueBound : learnerQueueBudget H W=(queueStartPolynomial g).eval x := by
    simp only [queueStartPolynomial,learnerQueueBudget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    rw [word,level]
  refine ⟨⟨queue.2.1 _ hist,registers.1,replayObservedBlock hmn s hist,registers.2.1,?_⟩,?_⟩
  · intro y
    exact ⟨(queue.2.2 y).2.1,(queue.2.2 y).1.trans_eq queueBound⟩
  · rw [Polynomial.eval_add]
    exact Nat.add_le_add registers.2.2 (queue.1.trans_eq queueBound)

#print axioms startMemory
end RestlessMatchings.NativeSolver
