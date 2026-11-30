import SolverAudit.FitLayout
import SolverAudit.FitProgram
import SolverAudit.FitInput

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open RedrawFit RedrawRuntime CostedLP OAI.ExactQuantumFactoring.BitStackProgram

private theorem normZ : normalizedValue zero = 0 := by decide
private theorem normO : normalizedValue one = 1 := by decide
private theorem normN : normalizedValue minusOne = -1 := by decide
private theorem normT : normalizedValue minusTwo = -2 := by decide

private theorem flatLt {s : ℕ} (i j : Fin s) : i.val*s+j.val < s*s := by
  have h := Nat.mul_le_mul_right s (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  omega

private theorem flatDiv {s : ℕ} (i j : Fin s) :
    (i.val*s+j.val)/s=i.val ∧ (i.val*s+j.val)%s=j.val := by
  have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
  constructor
  · rw [Nat.add_comm, Nat.mul_comm i.val s, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · simp [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem inRow {s : ℕ} (i l m : Fin s) :
    ((2+s+i.val*s-1 < 2+s+l.val*s+m.val ∧
       2+s+l.val*s+m.val < 2+s+(i.val+1)*s) ↔ l=i) := by
  rw [Nat.add_mul, Nat.one_mul]
  rcases lt_trichotomy l.val i.val with h | h | h
  · have a := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at a
    constructor <;> intro q
    · omega
    · subst i; omega
  · apply Fin.ext at h
    subst l
    omega
  · have a := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at a
    constructor <;> intro q
    · omega
    · subst i; omega

private theorem flatEq {s : ℕ} (i j k l : Fin s) :
    (k.val*s+l.val=i.val*s+j.val) ↔ (k=i ∧ l=j) := by
  constructor
  · intro h
    have a := congrArg (· / s) h
    have b := congrArg (· % s) h
    exact ⟨Fin.ext ((flatDiv k l).1.symm.trans (a.trans (flatDiv i j).1)),
      Fin.ext ((flatDiv k l).2.symm.trans (b.trans (flatDiv i j).2))⟩
  · rintro ⟨rfl,rfl⟩; rfl

private def mark (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

private theorem weightSum {s : ℕ} (v : Var (Fin s)) :
    (∑ j, basis (weight j)) v = mark (1 < (fitCols s v).val ∧ (fitCols s v).val < 2+s) := by
  rcases v with b | (l | ⟨l,m⟩)
  · cases b <;> simp [Finset.sum_apply,basis,weight,mark,fitColRank] <;> omega
  · simp [Finset.sum_apply,basis,weight,mark,fitColRank,l.isLt] <;> omega
  · simp [Finset.sum_apply,basis,weight,mark,fitColRank] <;> omega

private theorem errorSum {s : ℕ} (i : Fin s) (v : Var (Fin s)) :
    (∑ j, basis (error i j)) v = mark (2+s+i.val*s-1 < (fitCols s v).val ∧
       (fitCols s v).val < 2+s+(i.val+1)*s) := by
  rcases v with b | (l | ⟨l,m⟩)
  · cases b <;> simp [Finset.sum_apply,basis,error,mark,fitColRank]
    all_goals omega
  · simp [Finset.sum_apply,basis,error,mark,fitColRank]
    omega
  · simp only [fitColRank,inRow]
    by_cases h : l=i <;> simp [mark,h,Finset.sum_apply,basis,error,Prod.ext_iff]

private theorem basisRank {s : ℕ} (u v : Var (Fin s)) :
    basis u v = mark ((fitCols s v).val=(fitCols s u).val) := by
  simp [basis,mark,Fin.val_inj]

private theorem rowCard (s : ℕ) : rows s=Fintype.card (Row (Fin s)) := by
  simp [rows,Row,Fintype.card_sum,Fintype.card_prod]; ring
private theorem colCard (s : ℕ) : cols s=Fintype.card (Var (Fin s)) := by
  simp [cols,Var,Fintype.card_sum,Fintype.card_prod]; ring

private def coeff (s r c : ℕ) : ℚ :=
  let z := 4+2*s
  let i := r-(4+s)
  let k := (r-z)%(s*s)
  let center := (c=0 ∧ k/s=k%s) ∨ c=2+k%s
  let dev := c=2+s+k
  if r < 4 then
    if r=0 then -mark (c=0) else if r=1 then mark (c=0) else
      if r=2 then mark (c=0 ∨ 1 < c ∧ c < 2+s) else -mark (c=0 ∨ 1 < c ∧ c < 2+s)
  else if r < 4+s then -mark (c=2+(r-4))
  else if r < z then if c=1 then -2 else mark (2+s+i*s-1 < c ∧ c < 2+s+(i+1)*s)
  else if r < z+s*s then -mark center
  else if r < z+2*(s*s) then if center then 1 else -mark dev
  else -mark (center ∨ dev)

private theorem addrAdd (x : Context) (a b : Address) : (a+b).val x=a.val x+b.val x := rfl
private theorem addrSub (x : Context) (a b : Address) : (a-b).val x=a.val x-b.val x := rfl
private theorem addrMul (x : Context) (a b : Address) : (a*b).val x=a.val x*b.val x := rfl
private theorem addrDiv (x : Context) (a b : Address) : (a/b).val x=a.val x/b.val x := rfl
private theorem addrMod (x : Context) (a b : Address) : (a%b).val x=a.val x%b.val x := rfl
private theorem addrLit (x : Context) (k : ℕ) : (OfNat.ofNat k : Address).val x=k := rfl

private def holds (x : Context) : Check → Prop
  | .lt a b => a.val x < b.val x
  | .eq a b => a.val x=b.val x
  | .both a b => holds x a ∧ holds x b
  | .either a b => holds x a ∨ holds x b
private theorem holds_correct (x : Context) (v : Check) : v.val x=true ↔ holds x v := by
  induction v <;> simp [Check.val,holds, *]
private noncomputable def amount (x : Context) : Cell → ℚ := by
  classical
  exact fun
    | .const a => normalizedValue a
    | .rho => normalizedValue x.2.2.2.1
    | .negP0 => normalizedValue (flip x.2.2.2.2.1)
    | .datum b i => normalizedValue (unsigned b (readTable ([],[]) x.2.2.2.2.2 (i.val x)))
    | .select p a b => if holds x p then amount x a else amount x b
private theorem amount_correct (x : Context) (v : Cell) :
    normalizedValue (v.val x)=amount x v := by
  induction v with
  | select p a b ha hb =>
    by_cases h : holds x p <;> simp [Cell.val,amount,holds_correct,h,ha,hb]
  | _ => rfl

private theorem coeffEval (s r c : ℕ) (u v : SignedPair) (ds : List PairWords) :
    normalizedValue (coefficient.val (r,c,s,u,v,ds)) = coeff s r c := by
  rw [amount_correct]
  simp only [coefficient,amount,holds,addrAdd,addrSub,addrMul,addrDiv,addrMod,addrLit,Address.val,
    coeff, mark,normZ,normO,normN,normT,neg_ite,neg_zero]

private theorem disjointMarks (a b : Prop) [Decidable a] [Decidable b]
    (h : a → ¬b) : mark (a∨b)=mark a+mark b := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all [mark]

private theorem centerValue {s : ℕ} (i j : Fin s) (v : Var (Fin s)) :
    cell i j v = mark (((fitCols s v).val=0 ∧ i.val=j.val) ∨
      (fitCols s v).val=2+j.val) := by
  rw [disjointMarks _ _ (by rintro ⟨h,_⟩; omega)]
  by_cases h : i=j
  · subst j
    simp [cell,basisRank,fitColRank,theta,weight]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [cell,h,h',mark,basisRank,fitColRank,weight]

private theorem coefficientCorrect {s : ℕ} (data : Fin s → Fin s → ℚ) (ρ p₀ : ℚ)
    (r : Row (Fin s)) (v : Var (Fin s)) :
    coeff s (fitRows s r).val (fitCols s v).val=fitMatrix data ρ p₀ r v := by
  let c := (fitCols s v).val
  have θ : basis theta v=mark (c=0) := by rw [basisRank]; rfl
  have rad : basis radius v=mark (c=1) := by rw [basisRank]; rfl
  have wt (j : Fin s) : basis (weight j) v=mark (c=2+j.val) := by
    rw [basisRank,fitColRank s (weight j)]; rfl
  have err (i j : Fin s) : basis (error i j) v=mark (c=2+s+(i.val*s+j.val)) := by
    rw [basisRank,fitColRank s (error i j)]; simp only [error,Nat.add_assoc]; rfl
  change coeff s _ c = (row data ρ p₀ r).1 v
  rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
  · have splitSum := disjointMarks (c=0) (1 < c ∧ c < 2+s) (by omega)
    have ws : (∑ j, basis (weight j)) v = mark (1 < c ∧ c < 2+s) := weightSum v
    fin_cases k <;> simp only [coeff,fitRowRank,row,Pi.neg_apply,Pi.add_apply,θ,ws] <;> norm_num <;> rw [splitSum] <;> ring
  · have hi := i.isLt
    cases tag
    · have stop : 4+0*s+i.val < 4+s := by omega
      simp [coeff,fitRowRank,row,wt,show ¬4+i.val < 4 by omega,show 4+i.val < 4+s by omega]
    · have start : ¬4+s+i.val < 4+s := by omega
      have stop : 4+s+i.val < 4+2*s := by omega
      have vrow := errorSum i v
      rw [show (fitCols s v).val=c from rfl] at vrow
      have sc : 4+s+i.val-(4+s)=i.val := by omega
      rw [fitRowRank]; change coeff s (4+1*s+i.val) c = _
      rw [one_mul]; simp only [coeff,if_neg (by omega : ¬4+s+i.val < 4),
        if_neg start,if_pos stop,sc,row,Pi.sub_apply,vrow,rad]
      by_cases h : c=1
      · have h' : ¬(2+s+i.val*s-1 < c ∧ c < 2+s+(i.val+1)*s) := by omega
        rw [if_pos h]; simp only [mark,if_neg h',if_pos h]; norm_num
      · simp [h,mark]
  · have hi := i.isLt
    have hj := j.isLt
    let a := i.val*s+j.val
    have ha : a < s*s := flatLt i j
    have hadd (q : ℕ) : 4+2*s+q*(s*s)+i.val*s+j.val-(4+2*s)=q*(s*s)+a := by
      dsimp [a]; omega
    have hm (q : ℕ) : (q*(s*s)+a)%(s*s)=a := by simp [Nat.add_comm,Nat.mod_eq_of_lt ha]
    have zeroBlock (q : ℕ) : ¬4+2*s+q*(s*s)+i.val*s+j.val < 4 := by omega
    have oneBlock (q : ℕ) : ¬4+2*s+q*(s*s)+i.val*s+j.val < 4+s := by omega
    have twoBlock (q : ℕ) : ¬4+2*s+q*(s*s)+i.val*s+j.val < 4+2*s := by omega
    have cellval := centerValue i j v
    change cell i j v=mark ((c=0 ∧ i.val=j.val) ∨ c=2+j.val) at cellval
    let cen := (c=0 ∧ i.val=j.val) ∨ c=2+j.val
    let dev := c=2+s+a
    have apart : cen → ¬dev := by dsimp [cen,dev,a]; omega
    have after : 4+2*s+i.val*s+j.val < 4+2*s+s*s := by dsimp [a] at ha; omega
    have after1 : 4+2*s+s*s+i.val*s+j.val < 4+2*s+2*(s*s) := by dsimp [a] at ha; omega
    rw [fitRowRank]
    change coeff s (4+2*s+k.val*(s*s)+i.val*s+j.val) c = _
    simp only [coeff,if_neg (zeroBlock k.val),if_neg (oneBlock k.val),if_neg (twoBlock k.val),
      hadd k.val,hm k.val,show a/s=i.val from (flatDiv i j).1,show a%s=j.val from (flatDiv i j).2]
    fin_cases k <;>
      simp only [row,Pi.neg_apply,Pi.sub_apply,cellval,err,Fin.zero_eta,Fin.val_zero,Fin.val_one,
        Fin.val_two,zero_mul,one_mul,Nat.add_zero,after,after1,if_true]
    all_goals dsimp [a] at *; split_ifs <;> simp only [mark] <;> split_ifs <;> norm_num <;> omega

def fraction (p : PairWords) : ℚ := (binaryValue p.1 : ℚ)/binaryValue p.2
private theorem normUnsigned (b : Bool) (p : PairWords) :
    normalizedValue (unsigned b p) = if b then -fraction p else fraction p := by
  cases b <;> simp [normalizedValue,unsigned,intOfSign,Rat.mkRat_eq_div,fraction,neg_div]
private theorem normFlip (a : SignedPair) : normalizedValue (flip a) = -normalizedValue a := by
  rcases a with ⟨b,n,d⟩
  cases b <;> simp [normalizedValue,flip,intOfSign,Rat.mkRat_eq_div,neg_div]

private def rhsValue (s r : ℕ) (u v : SignedPair) (ds : List PairWords) : ℚ :=
  let z := 4+2*s
  let k := (r-z)%(s*s)
  let e := fraction (readTable ([],[]) ds k)
  if r < 4 then if r=1 then normalizedValue u else if r=2 then 1 else if r=3 then -1 else 0
  else if r < z then 0 else if r < z+s*s then -normalizedValue v
  else if r < z+2*(s*s) then e else -e
private theorem rhsEval (s r : ℕ) (u v : SignedPair) (ds : List PairWords) :
    normalizedValue (rightHandSide.val (r,0,s,u,v,ds))=rhsValue s r u v ds := by
  rw [amount_correct]
  simp only [rightHandSide,amount,holds,addrAdd,addrSub,addrMul,addrMod,addrLit,
    Address.val,rhsValue,normZ,normO,normN,normFlip,normUnsigned,if_true,if_false,Bool.false_eq_true]

private theorem rhsCorrect {s : ℕ} (u v : SignedPair) (ds : List PairWords)
    (data : Fin s → Fin s → ℚ) (hd : ∀ i j, fraction (readTable ([],[]) ds (i.val*s+j.val))=data i j)
    (r : Row (Fin s)) :
    rhsValue s (fitRows s r).val u v ds = fitRhs data (normalizedValue u) (normalizedValue v) r := by
  rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
  · fin_cases k <;> rfl
  · cases tag <;> simp (disch := omega) [fitRowRank,rhsValue,fitRhs,row] <;> split_ifs <;> first | rfl | omega
  · let a := i.val*s+j.val
    have ha : a < s*s := flatLt i j
    have hadd (q : ℕ) : 4+2*s+q*(s*s)+i.val*s+j.val-(4+2*s)=q*(s*s)+a := by
      dsimp [a]; omega
    have hm (q : ℕ) : (q*(s*s)+a)%(s*s)=a := by simp [Nat.add_comm,Nat.mod_eq_of_lt ha]
    have hD := hd i j
    change fraction (readTable ([],[]) ds a)=data i j at hD
    fin_cases k <;>
      simp only [rhsValue,fitRowRank,hadd,hm,hD,fitRhs,row] <;>
      norm_num only [Fin.zero_eta,Fin.val_zero,Fin.val_one,Fin.val_two,zero_mul,one_mul,Nat.add_zero] <;>
      split_ifs <;> dsimp [a] at ha <;> first | rfl | omega

private theorem rangeOfFn {α} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

/-- The rational matrix, right-hand side and objective obtained by normalizing
    the actual computed words agree in every position with the fitter. -/
theorem normalizeBuildTape {s : ℕ} (u v : SignedPair) (ds : List PairWords)
    (data : Fin s → Fin s → ℚ) (hd : ∀ i j, fraction (readTable ([],[]) ds (i.val*s+j.val))=data i j) :
    (buildTape (s,u,v,ds)).map normalizedValue =
      fitTape (normalizedValue u) (normalizedValue v) data (fitRows s) (fitCols s) := by
  let ρ := normalizedValue u
  let p := normalizedValue v
  have mc (i j) : normalizedValue (coefficient.val (i.val,j.val,s,u,v,ds)) =
      fitMatrix data ρ p ((fitRows s).symm i) ((fitCols s).symm j) := by
    rw [coeffEval,← coefficientCorrect]
    simp
  have rh (i) : normalizedValue (rightHandSide.val (i.val,0,s,u,v,ds)) =
      fitRhs data ρ p ((fitRows s).symm i) := by
    rw [rhsEval,← rhsCorrect u v ds data hd]
    simp
  have ob (j : Fin (Fintype.card (Var (Fin s)))) :
      normalizedValue (objective.val (0,j.val,s,u,v,ds))=minimize radius ((fitCols s).symm j) := by
    have h : j.val=1 ↔ radius=(fitCols s).symm j := by
      rw [← (fitCols s).injective.eq_iff,Equiv.apply_symm_apply]
      rw [← Fin.val_inj]
      change j.val=1 ↔ 1=j.val; exact eq_comm
    simp only [objective,Cell.val,Check.val,addrLit,Address.val,decide_eq_true_eq,
      apply_ite normalizedValue,normZ,normN,minimize,h]
  simp only [buildTape,rowCard,colCard,fitTape,List.map_append,List.map_flatten,
    List.map_map,Function.comp_def,rangeOfFn,List.map_ofFn,mc,rh,ob] <;> rfl

theorem fitMachineRun (g : Engine) {s : ℕ} (u v : SignedPair) (ds : List PairWords)
    (data : Fin s → Fin s → ℚ) (hd : ∀ i j, fraction (readTable ([],[]) ds (i.val*s+j.val))=data i j) :
    let x : Source := (s,u,v,ds)
    ticks g x ≤ (execute g).bound.eval (srcCode x).length ∧
    Runs (execute g).program (singletonStore (execute g).input (srcCode x))
      (singletonStore (execute g).output (solutionCode (g.result
        (Fintype.card (Row (Fin s)),Fintype.card (Var (Fin s)),
          fitTape (normalizedValue u) (normalizedValue v) data (fitRows s) (fitCols s))))) (ticks g x) := by
  simpa only [rowCard,colCard,normalizeBuildTape u v ds data hd] using ticks_spec g (s,u,v,ds)

#print axioms fitMachineRun
end RestlessMatchings.NativeSolver.Binary.FitMachine
