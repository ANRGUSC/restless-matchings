import Statements.RedrawRuntimeKernel
import Proofs.RedrawRuntimeBits
import Proofs.RedrawFit

namespace RestlessMatchings.RedrawRuntime.Binary
open Prediction Estimation RedrawFit

private theorem step_spec (a b c : Word) (x : Fraction) (B W : ℕ)
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hc : c.length ≤ B)
    (hx : x.numerator.length ≤ W) (hy : x.denominator.length ≤ W)
    (pc : 0 < value c) (py : 0 < value x.denominator) :
    let z := kernelStep a b c x
    z.1.ratio = (value a : ℚ)/value c*x.ratio+(value b : ℚ)/value c ∧
    0 < value z.1.denominator ∧ z.1.numerator.length ≤ W+2*B+1 ∧
    z.1.denominator.length ≤ W+2*B+1 ∧ z.2 ≤ 6+(3*B+2)*(W+2*B+3) := by
  obtain ⟨av,aw,ac⟩ := mul_spec a x.numerator
  obtain ⟨bv,bw,bc⟩ := mul_spec b x.denominator
  obtain ⟨cv,cw,cc⟩ := mul_spec c x.denominator
  obtain ⟨sv,sw,sc⟩ := add_spec (mul a x.numerator).1 (mul b x.denominator).1 false
  have bound (l z : ℕ) (hl : l ≤ B) (hz : z ≤ W) :
      1+l*(z+2*l+3) ≤ 1+B*(W+2*B+3) :=
    Nat.add_le_add_left (Nat.mul_le_mul hl (by omega)) 1
  have ca := ac.trans (bound _ _ ha hx)
  have cb := bc.trans (bound _ _ hb hy)
  have cs := cc.trans (bound _ _ hc hy)
  have sumcost : (add (mul a x.numerator).1 (mul b x.denominator).1 false).2 ≤ W+2*B+1 := by omega
  dsimp only [kernelStep]
  refine ⟨?_,by rw [cv]; exact Nat.mul_pos pc py,by omega,by omega,?_⟩
  · simp only [Fraction.ratio,sv,av,bv,cv,Bool.toNat_false,Nat.add_zero,Nat.cast_add,
      Nat.cast_mul]
    have pc' : (value c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt pc)
    have py' : (value x.denominator : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt py)
    field_simp
  · nlinarith only [ca,cb,cs,sumcost]

private theorem table_spec (a b c : Word) (B : ℕ) (diag : Bool) (D : ℕ) (f : ℕ → ℝ)
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hc : c.length ≤ B) (pc : 0 < value c)
    (start : f 0 = diag.toNat) (step : ∀ d, f (d+1) = (value a : ℝ)/value c*f d+(value b : ℝ)/value c) :
    let t := kernelTable a b c diag D
    let W := 1+(2*B+1)*D
    (t.current.ratio : ℝ) = f D ∧ 0 < value t.current.denominator ∧
    t.current.numerator.length ≤ W ∧ t.current.denominator.length ≤ W ∧
    (t.current::t.previous).map (fun x => (x.ratio:ℝ)) = (List.range (D+1)).reverse.map f ∧
    t.cost ≤ 1+D*(8+(3*B+2)*(W+2*B+3)) := by
  induction D with
  | zero => cases diag <;> simp [kernelTable,Fraction.ratio,value,start]
  | succ D ih =>
    let t := kernelTable a b c diag D
    let W := 1+(2*B+1)*D
    obtain ⟨val,den,nw,dw,rows,budget⟩ := ih
    obtain ⟨number,pos,nlen,dlen,cost⟩ := step_spec a b c t.current B W ha hb hc nw dw pc den
    let next := kernelStep a b c t.current
    have actual : (next.1.ratio : ℝ) = f (D+1) := by
      rw [step D,←val]
      have castEq := congrArg (fun q : ℚ => (q : ℝ)) number
      simpa only [next,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using castEq
    change _ ∧ _
    dsimp only [kernelTable]
    refine ⟨actual,pos,by simpa [t,W,Nat.mul_add,Nat.add_assoc] using nlen,
      by simpa [t,W,Nat.mul_add,Nat.add_assoc] using dlen,?_,?_⟩
    · rw [List.range_succ (n:=D+1),List.reverse_append]
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.map_cons,List.nil_append]
      exact congrArg₂ List.cons actual rows
    · let bound := 8+(3*B+2)*(1+(2*B+1)*(D+1)+2*B+3)
      have large : W+2*B+3 ≤ 1+(2*B+1)*(D+1)+2*B+3 := by dsimp [W]; rw [Nat.mul_succ]; omega
      have growth := Nat.mul_le_mul_left (3*B+2) large
      have high : 8+(3*B+2)*(W+2*B+3) ≤ bound := Nat.add_le_add_left growth 8
      have budget' : t.cost ≤ 1+D*bound := budget.trans (Nat.add_le_add_left (Nat.mul_le_mul_left D high) 1)
      have this : next.2+1 ≤ bound := by dsimp only [next,bound]; omega
      change t.cost+next.2+1 ≤ 1+(D+1)*bound
      rw [Nat.succ_mul]; omega

theorem fittedKernelRuntime : FittedKernelRuntime := by
  intro S _ _ _ ρ p₀ fit i j θ ω w D ht hw pt pw htn htd hwn hwd
  let a := mul θ.numerator ω.denominator
  let b := mul θ.denominator ω.numerator
  let c := mul θ.denominator ω.denominator
  let f := fun d => probability (predict fit.law (Law.point i) d) (·=j)
  have ⟨av,aw,ac⟩ := mul_spec θ.numerator ω.denominator
  have ⟨bv,bw,bc⟩ := mul_spec θ.denominator ω.numerator
  have ⟨cv,cw,cc⟩ := mul_spec θ.denominator ω.denominator
  have pc : 0 < value c.1 := by change 0 < value (mul _ _).1; rw [cv]; exact Nat.mul_pos pt pw
  have p1 : (value θ.denominator : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt pt)
  have p2 : (value ω.denominator : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt pw)
  have theta : (value a.1 : ℝ)/value c.1 = (fit.persistence:ℝ) := by
    rw [←ht]; simp only [a,c,av,cv,Fraction.ratio,Rat.cast_div,Rat.cast_natCast,Nat.cast_mul]
    field_simp
  have weight : (value b.1 : ℝ)/value c.1 = (fit.weights j : ℝ) := by
    rw [←hw]; simp only [b,c,bv,cv,Fraction.ratio,Rat.cast_div,Rat.cast_natCast,Nat.cast_mul]
    field_simp
  have start : f 0 = (decide (i=j)).toNat := by
    by_cases h : i=j <;> simp [f,probability,predict,Law.point,indicator,h]
  have recur (d) : f (d+1) = (value a.1 : ℝ)/value c.1*f d+(value b.1 : ℝ)/value c.1 := by
    rw [theta,weight]
    let μ := predict fit.law (Law.point i) d
    change μ.mean (fun x => probability (fit.law x) (·=j)) = _*μ.mean (indicator (·=j))+_
    have single (x : S) : probability (fit.law x) (·=j) =
        (fit.persistence:ℝ)*indicator (·=j) x+(fit.weights j:ℝ) := by
      rw [Fit.singleton]; by_cases h : x=j <;> simp [entry,indicator,h]
    simp only [single,Law.add,Law.scale,Law.constant]
  obtain ⟨_,_,_,_,rows,budget⟩ := table_spec a.1 b.1 c.1 (3*w) (decide (i=j)) D f
    (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [c]; omega) pc start recur
  refine ⟨rows,?_⟩
  have bound (l z : ℕ) (hl : l ≤ w) (hz : z ≤ w) : 1+l*(z+2*l+3) ≤ 1+w*(3*w+3) :=
    Nat.add_le_add_left (Nat.mul_le_mul hl (by omega)) 1
  have ca := ac.trans (bound _ _ htn hwd)
  have cb := bc.trans (bound _ _ htd hwn)
  have cs := cc.trans (bound _ _ htd hwd)
  change a.2+b.2+c.2+_+1 ≤ _
  dsimp only [a,b,c] at budget ⊢
  nlinarith only [ca,cb,cs,budget]

#print axioms fittedKernelRuntime
end RestlessMatchings.RedrawRuntime.Binary
