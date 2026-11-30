import Statements.RedrawRuntimeBits
import Proofs.RedrawRuntime
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.RedrawRuntime.Binary

private theorem column (x y c : Bool) :
    (addDigit x y c).1.toNat + 2*(addDigit x y c).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

theorem add_spec (x y : Word) (c : Bool) :
    value (add x y c).1 = value x + value y + c.toNat ∧
    (add x y c).1.length ≤ max x.length y.length + 1 ∧
    (add x y c).2 = max x.length y.length + 1 := by
  induction x generalizing y c with
  | nil =>
    induction y generalizing c with
    | nil => cases c <;> simp [add,value]
    | cons b bs ih =>
      obtain ⟨eq,sz,cost⟩ := ih (addDigit false b c).2
      have bit := column false b c
      simp only [add,value,List.length_cons,List.length_nil,Bool.toNat_false,
        Nat.zero_add,Nat.max_eq_right (Nat.zero_le _)] at eq sz cost bit ⊢
      omega
  | cons a as ih =>
    cases y with
    | nil =>
      obtain ⟨eq,sz,cost⟩ := ih [] (addDigit a false c).2
      have bit := column a false c
      simp only [add,value,List.length_cons,List.length_nil,Bool.toNat_false,
        Nat.add_zero,Nat.max_eq_left (Nat.zero_le _)] at eq sz cost bit ⊢
      omega
    | cons b bs =>
      obtain ⟨eq,sz,cost⟩ := ih bs (addDigit a b c).2
      have bit := column a b c
      simp only [add,value,List.length_cons] at eq sz cost bit ⊢
      omega

theorem mul_spec (x y : Word) :
    value (mul x y).1 = value x * value y ∧
    (mul x y).1.length ≤ y.length + 2*x.length ∧
    (mul x y).2 ≤ 1 + x.length*(y.length+2*x.length+3) := by
  induction x with
  | nil => simp [mul,value]
  | cons a xs ih =>
    obtain ⟨eq,sz,cost⟩ := ih
    have ⟨ae,asize,ac⟩ := add_spec (false::(mul xs y).1) y false
    cases a with
    | false =>
      simp only [mul,Bool.false_eq_true,if_false,value,Bool.toNat_false,Nat.zero_add,
        List.length_cons,eq,Nat.mul_assoc]
      refine ⟨True.intro,by omega,?_⟩
      nlinarith
    | true =>
      simp only [mul,if_true,List.length_cons]
      simp only [value,Bool.toNat_false,Bool.toNat_true,Nat.zero_add,Nat.add_zero,
        eq,List.length_cons] at ae asize ac ⊢
      refine ⟨by rw [ae]; ring,by omega,?_⟩
      have : (add (false::(mul xs y).1) y false).2 ≤ y.length+2*xs.length+2 := by omega
      nlinarith

theorem cmp_spec (x y : Word) (c : Bool) :
    ((leDigits x y c).1 = true ↔ value x < value y ∨ (value x = value y ∧ c = true)) ∧
    (leDigits x y c).2 = max x.length y.length+1 := by
  induction x generalizing y c with
  | nil =>
    induction y generalizing c with
    | nil => cases c <;> simp [leDigits,value]
    | cons b bs ih =>
      cases b <;> cases c <;>
        simp only [leDigits,if_false,if_true,Bool.false_eq_true] <;>
        rw [(ih _).1,(ih _).2] <;>
        simp [value] <;> omega
  | cons a as ih =>
    cases y with
    | nil =>
      cases a <;> cases c <;>
        simp only [leDigits,if_false,if_true,Bool.false_eq_true] <;>
        rw [(ih [] _).1,(ih [] _).2] <;>
        simp [value]
    | cons b bs =>
      cases a <;> cases b <;> cases c <;>
        simp only [leDigits,if_false,if_true,Bool.false_eq_true,Bool.true_eq_false] <;>
        rw [(ih bs _).1,(ih bs _).2] <;>
        simp [value] <;> omega

theorem cutoffDigitCost : CutoffDigitCost := by
  intro a b u v fuel
  induction fuel generalizing u v with
  | zero => intro B W ha hb hu hv; simp [search,cutoffLoop]
  | succ f ih =>
    intro B W ha hb hu hv
    have cmp := cmp_spec u v true
    have same : (leDigits u v true).1 = true ↔ value u ≤ value v := by
      rw [cmp.1]; simp; omega
    have small : (leDigits u v true).2 ≤ W+1 := by rw [cmp.2]; omega
    by_cases yes : (leDigits u v true).1 = true
    · simp only [search,if_pos yes,cutoffLoop,if_pos (same.mp yes)]
      refine ⟨True.intro,?_⟩
      nlinarith
    · have hn : ¬ value u ≤ value v := fun h => yes (same.mpr h)
      obtain ⟨au,aus,auc⟩ := mul_spec a u
      obtain ⟨bv,bvs,bvc⟩ := mul_spec b v
      let d := (search a b f (mul a u).1 (mul b v).1).1
      obtain ⟨age,cost⟩ := ih (mul a u).1 (mul b v).1 B (W+2*B) ha hb (by omega) (by omega)
      change _ ≤ 1+d*(5+(2*B+3)*(W+2*B+2*B*(d+1)+4)) at cost
      simp only [search,if_neg yes,cutoffLoop,if_neg hn]
      refine ⟨?_,?_⟩
      · rw [age,au,bv]; simp only [Nat.mul_comm]
      · have localA : (mul a u).2 ≤ 1+B*(W+2*B+3) := auc.trans
          (Nat.add_le_add_left (Nat.mul_le_mul ha (by omega)) 1)
        have localB : (mul b v).2 ≤ 1+B*(W+2*B+3) := bvc.trans
          (Nat.add_le_add_left (Nat.mul_le_mul hb (by omega)) 1)
        change _ ≤ 1+(d+1)*(5+(2*B+3)*(W+2*B*(d+1+1)+4))
        let width := W+2*B*(d+1+1)+4
        have bigger : 2*B ≤ 2*B*(d+1+1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have wh : W+2*B+3 ≤ width := by dsimp [width]; omega
        have mh := Nat.mul_le_mul_left (2*B) wh
        have oneStep : (leDigits u v true).2+(mul a u).2+(mul b v).2+1 ≤
            5+(2*B+3)*width := by nlinarith only [mh,wh,small,localA,localB]
        have shift : W+2*B+2*B*(d+1)+4 = width := by dsimp [width]; ring
        rw [shift] at cost
        change _ ≤ 1+(d+1)*(5+(2*B+3)*width)
        nlinarith only [oneStep,cost]

#print axioms cutoffDigitCost

private def Halts (a b u v : Word) : Prop :=
  ∃ k : ℕ, (search a b k u v).1 < k

private theorem at_next {a b u v : Word} (hno : (leDigits u v true).1 ≠ true)
    (h : Halts a b u v) :
    ∃ f, f < Nat.find h ∧ (search a b f (mul a u).1 (mul b v).1).1 < f := by
  have spec := Nat.find_spec h
  cases split : Nat.find h with
  | zero => rw [split] at spec; omega
  | succ k =>
    rw [split] at spec
    simp only [search,if_neg hno] at spec
    exact ⟨k,by omega,by omega⟩

private theorem advances {a b u v : Word} (hno : (leDigits u v true).1 ≠ true)
    (h : Halts a b u v) : Halts a b (mul a u).1 (mul b v).1 :=
  let ⟨k,_,hk⟩ := at_next hno h
  ⟨k,hk⟩

/-- This executable loop stops at the first successful digit comparison.
Its termination proof is erased; it never constructs a fuel value. -/
private def scanToCutoff (a b u v : Word) (h : Halts a b u v) : ℕ × ℕ :=
  let cmp := leDigits u v true
  if hyes : cmp.1 = true then (1,cmp.2+1) else
    let ua := mul a u
    let vb := mul b v
    let tail := scanToCutoff a b ua.1 vb.1 (advances hyes h)
    (tail.1+1,cmp.2+ua.2+vb.2+tail.2+1)
termination_by Nat.find h
decreasing_by
  obtain ⟨k,lt,step⟩ := at_next hyes h
  exact (Nat.find_min' (advances hyes h) step).trans_lt lt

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

private theorem initial_early (a b t : Word) (hab : value a < value b) (ht : 0 < value t) :
    (search a b (1+value b*value t) (mul a t).1 b).1 < 1+value b*value t := by
  obtain ⟨_,_,_,_,analytic,_⟩ := cutoffAndEmpiricalEncoding.1 _ _ _ hab ht
  obtain ⟨age,_⟩ := cutoffDigitCost a b (mul a t).1 b (1+value b*value t)
    (max a.length b.length) (max (mul a t).1.length b.length)
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
  rw [age,(mul_spec a t).1,Nat.mul_comm (value a)]
  change (executableCutoff _ _ _).1 < _
  have hb : (0:ℝ) < value b := by exact_mod_cast (show 0 < value b by omega)
  have gap : 1 ≤ (value b:ℝ)-value a := by
    have hg : (value a:ℝ)+1 ≤ value b := by exact_mod_cast hab
    linarith
  have frac : (1-(value a:ℝ)/value b)⁻¹ ≤ (value b:ℝ) := by
    rw [one_sub_div (ne_of_gt hb),inv_div]
    exact (div_le_iff₀ (by linarith : 0 < (value b:ℝ)-value a)).mpr (by nlinarith)
  have log0 : 0 ≤ Real.log (value t) := Real.log_nonneg (by exact_mod_cast ht)
  have log_lt : Real.log (value t) < value t := by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr ht : (0:ℝ) < value t)]
  have strict := (mul_le_mul_of_nonneg_right frac log0).trans_lt
    (mul_lt_mul_of_pos_left log_lt hb)
  have := analytic.trans_lt (add_lt_add_right strict 1)
  exact_mod_cast this

/-- The horizon and both persistence parameters are supplied as binary
words. Only the initial shift-and-add and the successive digit tests and
updates survive proof erasure. -/
def learnerCutoff : CutoffProgram := fun a b t hab ht =>
  let u := mul a t
  let result := scanToCutoff a b u.1 b ⟨_,initial_early a b t hab ht⟩
  (result.1,u.2+result.2+1)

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
