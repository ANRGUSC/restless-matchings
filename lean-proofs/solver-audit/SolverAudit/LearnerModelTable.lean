import SolverAudit.LearnerModelWords
import SolverAudit.LearnerGraph

namespace RestlessMatchings.NativeSolver
open Polynomial OAI.Optimization.LinearProgramming.RAM
open MainRegret RedrawFit RedrawRuntime

noncomputable def fittedFieldsWork {m n : ℕ} (s : Edge m n → ℕ) {ρ p₀ : ℚ}
    (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀) (D h : ℕ) :=
  ∑ e : Edge m n, ∑ j : Fin (s e+1), ∑ d : Fin D, ((Binary.modelEntry (fit e) j D h (d.val+1)).2.2+32*(h+1))

noncomputable def fieldsPolynomial (g : Binary.Engine) : Polynomial ℕ :=
  (X^3*(Binary.modelEntryPolynomial+32*(X+1))).comp (learnerLayoutPolynomial g.B g.E)

theorem fittedFieldsBound {m n S R T : ℕ} (g : Binary.Engine) (s : Edge m n → ℕ)
    (size : ∀ e, s e+1 ≤ S) (ρ p₀ : ℚ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 < T)
    (fit : ∀ e, Fit (Fin (s e+1)) ρ p₀)
    (width : RedrawRuntime.outputWidth fit ≤ polyBound g.B g.E (fittingTapeBudget S T ρ p₀)) :
    let x := learnerInputSize m n S R T ρ p₀
    let h := (learnerLayoutPolynomial g.B g.E).eval x
    let D := (executableCutoff ρ.num.natAbs ρ.den T).1
    fittedFieldsWork s fit D h ≤ (fieldsPolynomial g).eval x ∧
      ∀ (e : Edge m n) (r : Fin (s e+1) → ℚ) (i j : Fin (s e+1)) (d : Fin D),
        let out := Binary.modelEntry (fit e) j D h (d.val+1)
        out.1=(fittedPriceInput (fit e) r D).switch i d ∧ out.2.1=(fittedPriceInput (fit e) r D).weight i j := by
  intro x h D
  obtain ⟨_,edges,_,state,hd,_,rows⟩ := learnerLayoutBound m n S R T g.B g.E ρ p₀ h0 h1 ht
  have point (e) (j : Fin (s e+1)) := rows fit width e j
  let a := R+3+2*g.B*(fittingTapeBudget S T ρ p₀+1)^g.E
  have cap (e) (j : Fin (s e+1)) : scalarDigits (fit e).persistence ≤ h ∧ scalarDigits ((fit e).weights j) ≤ h := by
    have given := point e j
    have lo : a ≤ modelFieldWidth a D := by dsimp only [modelFieldWidth]; rw [Nat.add_mul]; omega
    have bound : a ≤ h := lo.trans given.1
    exact ⟨given.2.1.trans bound,given.2.2.trans bound⟩
  have field (e) (r : Fin (s e+1) → ℚ) (i j : Fin (s e+1)) (d : Fin D) := Binary.modelEntry_spec
    (fit e) r i j d h1 (cap e j).1 (cap e j).2 (le_refl h) hd
  refine ⟨?_,fun e r i j d => ⟨(field e r i j d).1,(field e r i j d).2.1⟩⟩
  let unit := Binary.modelEntryPolynomial.eval h+32*(h+1)
  have cell (e j) : (∑ d : Fin D, ((Binary.modelEntry (fit e) j D h (d.val+1)).2.2+32*(h+1))) ≤ h*unit := by
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun d => fun _ =>
      Nat.add_le_add_right (field e (fun _ => 0) j j d).2.2 (32*(h+1)))
    apply bound.trans; simpa [unit] using Nat.mul_le_mul_right unit hd
  have row (e) : (∑ j : Fin (s e+1), ∑ d : Fin D, ((Binary.modelEntry (fit e) j D h (d.val+1)).2.2+32*(h+1))) ≤ h*(h*unit) := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cell e j)).trans
    simpa using Nat.mul_le_mul_right (h*unit) ((size e).trans state)
  have outer := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => row e)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at outer
  apply (outer.trans (Nat.mul_le_mul_right _ edges)).trans_eq
  simp only [fieldsPolynomial,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_one]
  change h*(h*(h*unit)) = h^3*unit
  ring

#print axioms fittedFieldsBound
end RestlessMatchings.NativeSolver
