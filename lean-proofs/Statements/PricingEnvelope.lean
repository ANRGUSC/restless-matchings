import Statements.BPMRuntimeLoop
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RestlessMatchings.Planning.BPMRuntime
open Polynomial

/-- Exponents and work bounds are polynomials in a common bound on source
dimensions and field lengths. The four polynomial arguments are the actual
solver register-size, rational normalization, scalar-output and vector-output
clocks. Applications can choose different precision polynomials for exact
pricing and finite-horizon learning. -/
structure PricingEnvelope where
  queryWidth : Polynomial ℕ
  outputWidth : Polynomial ℕ
  lane : Polynomial ℕ
  residualLane : Polynomial ℕ
  queryWork : Polynomial ℕ
  fullWork : Polynomial ℕ
  loopWork : Polynomial ℕ

noncomputable def pricingEnvelope (precision registers normalize scalar vector : Polynomial ℕ) : PricingEnvelope :=
  let h : Polynomial ℕ := X
  let ell := 1+2*h
  let width := 2+2*ell+h+h+precision
  let b := h+width+2
  let r := (h+1)*h+1
  let v := h+2
  let entries := r*v+r+v
  let f := (h+1)*(b+1)+2*b+1
  let bits := entries*(3+2*f)
  let B := b+registers.comp bits+2
  let w := (h+4)*(B+1)+2
  let W := (h+3)*(3*w+1)+3
  let primitive := fun x : Polynomial ℕ => 2*x+1+x*(20*x+4)+13*x+2
  let assembly := 3+(h+1)*(4*primitive (f+2)+2)+6*primitive (f+2)+32*(f+2)+20
  let charge := normalize.comp (8*w+12)+entries*assembly
  let source := w+v+r+v+entries*(f+3)+1
  let K := charge+scalar.comp source
  let update := 6+h*(4*primitive w+3)+6*primitive w+(2*w+2+w*(23*w+7))
  let gather := (1+h*(2*w+4))+(1+h*(4*primitive w+3))+4*(3*W+1)+6
  let residual := 6+h*(10*primitive W+8)+3*primitive W
  let overhead := 3+h*(2*w+3)+h*(update+h*(2*w+4)+w+h+7)+
    (1+h*gather)+residual+(h*(2*w+4)+h*(1+h)*(w+h+4)+h*(h+3)+4)
  ⟨b,B,w,W,K,charge+vector.comp source,(2+ell*width)*(h*(K+10*w+4)+overhead+2)⟩

noncomputable def exactPrecisionPolynomial : Polynomial ℕ := 2*(X+4)^9+2

/-- This theorem bounds binary widths at every reachable dyadic query before
choosing the solver's output lane. It also bounds the *specific* total return
cost expression used by the graph-loop theorem. -/
def PricingEnvelopeBound : Prop :=
  ∀ (precision registers normalize scalar vector : Polynomial ℕ) (h n e Δ u U : ℕ),
    n ≤ h → e ≤ h → Δ ≤ h → u ≤ 2^U → U ≤ precision.eval h →
    let E := pricingEnvelope precision registers normalize scalar vector
    let L := 1+2*Δ
    let den := 2^Nat.clog 2 (2*L^2*n*u)
    let width := 2+2*L.size+n.size+Δ.size+U
    let B := E.outputWidth.eval h
    let w := (e+4)*(B+1)+2
    let W := (n+3)*(3*w+1)+3
    h ≤ E.queryWidth.eval h ∧ den ≤ 2^(E.queryWidth.eval h) ∧
      2*Δ*den ≤ 2^(E.queryWidth.eval h) ∧ L ≤ 2^B ∧ u ≤ 2^w ∧
      E.queryWidth.eval h ≤ B ∧ B<w ∧ w ≤ E.lane.eval h ∧ W ≤ E.residualLane.eval h ∧
      (2+L*width)*(bipartitePassBudget n e w W (E.queryWork.eval h)+2) ≤ E.loopWork.eval h

end RestlessMatchings.Planning.BPMRuntime
