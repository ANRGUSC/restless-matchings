import Statements.PricingEnvelope
import Proofs.PriceLoopCost
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace RestlessMatchings.Planning.BPMRuntime
open Polynomial

theorem pricingEnvelopeBound : PricingEnvelopeBound := by
  intro pr reg norm scalar vector h n e Δ u U hn he hΔ hu hU E L den width B w W
  let el := 1+2*h
  let maxWidth := 2+2*el+h+h+pr.eval h
  let b := E.queryWidth.eval h
  have ell : L ≤ el := by dsimp [L,el]; omega
  have size (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have widthBound : width ≤ maxWidth := by
    dsimp only [width,maxWidth]
    have := size L
    have := size n
    have := size Δ
    omega
  have query : b=h+maxWidth+2 := by simp [b,E,pricingEnvelope,maxWidth,el]
  have maxB : b ≤ B := by simp [B,b,E,pricingEnvelope] <;> omega
  have hB : h ≤ b := by omega
  have pow (a k : ℕ) (le : a ≤ k) : (2:ℕ)^a ≤ 2^k := Nat.pow_le_pow_right (by decide) le
  have grid := CorrectedPricing.priceLoopCost n e Δ u U hu
  change Nat.clog 2 (2*L^2*n*u) ≤ width ∧ _ at grid
  have gd : den ≤ 2^b := pow _ _ (grid.1.trans (by omega))
  have head : 2*Δ*den ≤ 2^b := by
    calc _ = 2*(Δ*den) := by ring
         _ ≤ 2*(2^(Δ.size+width)) := Nat.mul_le_mul_left 2 grid.2.1
         _ = 2^(Δ.size+width+1) := by rw [pow_succ,Nat.mul_comm]
         _ ≤ _ := pow _ _ (by have := size Δ; omega)
  have lB : L ≤ 2^B := by
    exact (Nat.lt_size_self L).le.trans (pow _ _ (by
      have l := size L
      have le : el ≤ maxWidth := by dsimp [maxWidth]; omega
      omega))
  have bw : B<w := by dsimp [w]; nlinarith only [Nat.zero_le (e*(B+1))]
  have uw := hu.trans (pow _ _ (by dsimp [maxWidth] at query; omega : U ≤ w))
  have lane : E.lane.eval h = (h+4)*(B+1)+2 := by simp [E,pricingEnvelope,B]
  have residual : E.residualLane.eval h = (h+3)*(3*E.lane.eval h+1)+3 := by simp [E,pricingEnvelope]
  have small : w ≤ E.lane.eval h := by rw [lane]; dsimp only [w]; gcongr
  have smallW : W ≤ E.residualLane.eval h := by rw [residual]; dsimp only [W]; gcongr
  refine ⟨hB,gd,head,lB,uw,maxB,bw,small,smallW,?_⟩
  let w' := E.lane.eval h
  let W' := E.residualLane.eval h
  let K := E.queryWork.eval h
  have pass : bipartitePassBudget n e w W K ≤ bipartitePassBudget h h w' W' K := by
    unfold bipartitePassBudget sharedPassOverhead residualGatherBudget wideResidualBudget vertexUpdateBudget wordPrimitiveBudget
    dsimp only
    gcongr
  have bound : E.loopWork.eval h = (2+el*maxWidth)*(bipartitePassBudget h h w' W' K+2) := by
    simp [E,pricingEnvelope,el,maxWidth,w',W',K,bipartitePassBudget,sharedPassOverhead,
      residualGatherBudget,wideResidualBudget,vertexUpdateBudget,wordPrimitiveBudget,Nat.add_assoc]
  rw [bound]
  gcongr

#print axioms pricingEnvelopeBound
end RestlessMatchings.Planning.BPMRuntime
