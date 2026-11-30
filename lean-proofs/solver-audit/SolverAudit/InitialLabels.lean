import SolverAudit.FitRegisters
import SolverAudit.PriceMarshal
import Proofs.RedrawRuntimeLabels
import Proofs.RedrawRuntimeCover

namespace RestlessMatchings.NativeSolver.Binary.InitialLabels
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime MainRegret RedrawRegret Planning BPM BPMRuntime Estimation Polynomial

/-- Width, channel count, two endpoint numbers, computed cover length, and
    the last received state. Raw binary input strings may have high zeroes. -/
abbrev Source := ℕ × List Bool × List Bool × List Bool × List Bool × List Bool
private def restCode := prodCode id (prodCode id (prodCode id (prodCode id id)))
def code : Source → List Bool := prodCode unaryCode restCode
def naturalAge (r : Source) : ℕ :=
  let n := binaryValue r.2.1
  let block := ((n-binaryValue r.2.2.1)+binaryValue r.2.2.2.1)%n
  (n-1-block)*(binaryValue r.2.2.2.2.1+1)+1
def age (r : Source) := min (naturalAge r) (2^r.1-1)
def inputRow (r : Source) (key : MatchingCost.Edge) : SlotInput r.1 :=
  ⟨Word.ofNat r.1 (binaryValue r.2.2.2.2.2),Word.ofNat r.1 (age r),key⟩

private theorem unaryValue (w : ℕ) : binaryValue (unaryCode w)=2^w-1 := by
  have aux (k : ℕ) : binaryValue (unaryCode k)+1=2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 1+2*binaryValue (unaryCode k)+1 = _
      rw [pow_succ,←ih]; omega
  have := aux w; omega

noncomputable def labelMachine : P code (prodCode id id) (fun r =>
    (wordCells (inputRow r ([],[])).id,wordCells (inputRow r ([],[])).age)) := by
  let w := Procedure.first unaryCode restCode
  let body := Procedure.second unaryCode restCode
  let n := Procedure.normalize.comp ((Procedure.first id (prodCode id (prodCode id (prodCode id id)))).comp body)
  let next := (Procedure.second id (prodCode id (prodCode id (prodCode id id)))).comp body
  let i := Procedure.normalize.comp ((Procedure.first id (prodCode id (prodCode id id))).comp next)
  let next := (Procedure.second id (prodCode id (prodCode id id))).comp next
  let j := Procedure.normalize.comp ((Procedure.first id (prodCode id id)).comp next)
  let next := (Procedure.second id (prodCode id id)).comp next
  let q := Procedure.normalize.comp ((Procedure.first id id).comp next)
  let state := Procedure.normalize.comp ((Procedure.second id id).comp next)
  let one := Procedure.constant code Nat.bits 1
  let sub := Procedure.binarySub.comp (n.pair i)
  let block := Procedure.binaryMod.comp ((Procedure.binaryAdd.comp (sub.pair j)).pair n)
  let delay := Procedure.binarySub.comp ((Procedure.binarySub.comp (n.pair one)).pair block)
  let visits := Procedure.binaryAdd.comp (q.pair one)
  let total := Procedure.binaryAdd.comp ((Procedure.binaryMul.comp (delay.pair visits)).pair one)
  let rawW := ((Procedure.identity (id : List Bool → List Bool)).precompose unaryCode).comp w
  let cap := Procedure.normalize.comp rawW
  let clipped := chooseIf (Procedure.binaryLt.comp (total.pair cap)) total cap
  have capped : P code Nat.bits age := clipped.congrFun (by
    intro r
    change (if decide (naturalAge r < binaryValue (unaryCode r.1)) then naturalAge r else binaryValue (unaryCode r.1)) = age r
    simp only [unaryValue,age,decide_eq_true_eq,min_def]; split_ifs <;> omega)
  exact (wordProgram.comp (w.pair state)).pair (wordProgram.comp (w.pair capped))

noncomputable def ticks (r : Source) := (labelMachine.runs r).choose
theorem initialized (r : Source) : ticks r ≤ labelMachine.bound.eval (code r).length ∧
    Runs labelMachine.program (singletonStore labelMachine.input (code r))
      (singletonStore labelMachine.output (prodCode id id
        (wordCells (inputRow r ([],[])).id,wordCells (inputRow r ([],[])).age))) (ticks r) :=
  (labelMachine.runs r).choose_spec

def saveLast : List Bool → List Bool × ℕ
  | [] => ([],1)
  | x::xs => let rest := saveLast xs; (x::rest.1,rest.2+2)
theorem saveLast_spec (xs : List Bool) : saveLast xs=(xs,2*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [saveLast,ih]; omega

def saveBatch : List (List Bool) → List (List Bool) × ℕ
  | [] => ([],1)
  | xs::rest =>
    let field := saveLast xs
    let next := saveBatch rest
    (field.1::next.1,field.2+next.2+2)

/-- The exploration phase copies the newest received cell on each
    participating arm. The cost is per slot regardless of block duration. -/
theorem saveBatch_spec (xs : List (List Bool)) (h : ℕ) (fits : ∀ s∈xs, s.length ≤ h) :
    (saveBatch xs).1=xs ∧ (saveBatch xs).2 ≤ 1+xs.length*(2*h+3) := by
  induction xs with
  | nil => simp [saveBatch]
  | cons a l ih =>
    obtain ⟨saved,cost⟩ := ih (fun z hz => fits z (List.mem_cons_of_mem _ hz))
    have head := fits a List.mem_cons_self
    simp only [saveBatch,saveLast_spec,saved,List.length_cons,Nat.add_mul,Nat.one_mul,true_and]
    omega

/-- Each observation replaces the previous state immediately. The new input
    crosses this register once, including the first observation of a block. -/
def retained {s : ℕ} (saved : List Bool) : (q : ℕ) → Steps (Fin s) q → List Bool
  | 0,_ => saved
  | q+1,(y,ys) => retained (saveLast y.val.bits).1 q ys
theorem retainedFinal {s : ℕ} (x : Fin s) (q : ℕ) (ys : Steps (Fin s) q) :
    retained (saveLast x.val.bits).1 q ys=(finalState x q ys).val.bits := by
  induction q generalizing x with
  | zero => simp [retained,finalState,saveLast_spec]
  | succ q ih => obtain ⟨y,ys⟩ := ys; exact ih y ys

private theorem valueCompat (xs : List Bool) : binaryValue xs=RedrawRuntime.Binary.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [binaryValue,RedrawRuntime.Binary.value,ih]

private theorem coverLength (ns ts : List Bool) :
    (RedrawRuntime.Binary.coverWords ns ts).1.length ≤ (RedrawRuntime.Binary.coverWords ns ts).2 := by
  have bis (a b : List Bool) (k : ℕ) (lo : List Bool) :
      (RedrawRuntime.Binary.bisect a b k lo).1.length ≤ (RedrawRuntime.Binary.bisect a b k lo).2 := by
    induction k generalizing lo with
    | zero =>
      obtain ⟨_,l,c⟩ := RedrawRuntime.Binary.add_spec lo [true] false
      change (RedrawRuntime.Binary.add lo [true] false).1.length ≤ _
      exact l.trans c.ge
    | succ k ih =>
      dsimp only [RedrawRuntime.Binary.bisect]
      apply (ih _).trans; omega
  dsimp only [RedrawRuntime.Binary.coverWords]
  apply (bis _ _ _ _).trans; omega

def source {m n q : ℕ} {s : MainRegret.Edge m n → ℕ} (w : ℕ) (cover : List Bool)
    (hist : Data (fun e => Fin (s e+1)) q) (e : MainRegret.Edge m n) : Source :=
  (w,n.bits,e.1.val.bits,e.2.val.bits,cover,retained (saveLast (hist e).1.val.bits).1 q (hist e).2)

noncomputable def inputBudget (width : Polynomial ℕ) : Polynomial ℕ :=
  2*width+8*(X+1)+2*(200*(10*(2*X+4)+1)^3)+8
noncomputable def initPolynomial (width : Polynomial ℕ) : Polynomial ℕ :=
  X*X*(labelMachine.bound.comp (inputBudget width)+2*width+5)+1

/-- Same last observed state and capped prediction age as the paper's
    initialization map, for every edge and every exploration realization. -/
theorem initialRegisters {m n : ℕ} [NeZero n] (hmn : m ≤ n) (S R T : ℕ) (ht : 0 < T)
    (ρ p₀ : ℚ) (s : MainRegret.Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1)
    (price : Prices (fun e => Fin (s e+1))) (w : ℕ) (room : S ≤ 2^w)
    (key : MainRegret.Edge m n → MatchingCost.Edge) (ids : ∀ e, (key e).1.length ≤ w ∧ (key e).2.length ≤ w)
    (width : Polynomial ℕ) (hw : w ≤ width.eval (learnerInputSize m n S R T ρ p₀)) :
    let x := learnerInputSize m n S R T ρ p₀
    let cv := (RedrawRuntime.Binary.coverWords n.bits T.bits).1
    let slots := fun e => inputRow (source w cv hist e) (key e)
    RedrawRuntime.Labels.Represents key (initState hmn price _ hist).labels slots ∧
    (∀ e, let src := source w cv hist e
      Runs labelMachine.program (singletonStore labelMachine.input (code src))
        (singletonStore labelMachine.output (prodCode id id (wordCells (slots e).id,wordCells (slots e).age))) (ticks src)) ∧
    1+(∑ e, (ticks (source w cv hist e)+(key e).1.length+(key e).2.length+5)) ≤ (initPolynomial width).eval x := by
  intro x cv slots
  change w ≤ width.eval x at hw
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨cor,cost⟩ := RedrawRuntime.Binary.explorationDigitRuntime n T hn ht
  have qval : binaryValue cv=(executableCover n T).1 := by
    rw [valueCompat,cor,(coverSearchCorrect n T hn).1]
  have bits (a : ℕ) : a.bits.length ≤ a := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have rate : m ≤ x ∧ n ≤ x ∧ S ≤ x ∧ Nat.clog 2 (2*T) ≤ x := by dsimp only [x,learnerInputSize]; omega
  obtain ⟨mx,nx,sx,lg⟩ := rate
  have tmax : T ≤ 2^(Nat.clog 2 (2*T)) :=
    (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have tw : T.size ≤ x+1 := (Nat.size_le_size tmax).trans (by simp [Nat.size_pow]; omega)
  have nw : n.size ≤ x := (Nat.size_le.mpr Nat.lt_two_pow_self).trans nx
  have cvw : cv.length ≤ 200*(10*(2*x+4)+1)^3 :=
    (coverLength n.bits T.bits).trans (cost.trans (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega : 10*(n.size+T.size+2)+1 ≤ 10*(2*x+4)+1) 3)))
  refine ⟨?_,fun e => (initialized _).2,?_⟩
  · intro e
    let last := finalState (hist e).1 _ (hist e).2
    have small : last.val < 2^w := last.isLt.trans_le ((hs e).trans room)
    have idx : (n-e.1.val+e.2.val)%n=(coverIndex hmn e).val := rfl
    have cap : min (naturalAge (source w cv hist e)) (2^w-1) < 2^w :=
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) (by decide))
    refine ⟨?_,?_,rfl,(ids e).1,(ids e).2⟩
    · change (Word.ofNat w (binaryValue (retained _ _ _))).value=last.val
      rw [retainedFinal,binaryValue_bits,fromNat_exact small]
    · change (Word.ofNat w (age (source w cv hist e))).value = _
      rw [fromNat_exact (show age (source w cv hist e) < 2^w from cap)]
      simp only [age,naturalAge,source,binaryValue_bits,idx,qval,initState,BPM.age]
  · have each (e) : ticks (source w cv hist e)+(key e).1.length+(key e).2.length+5 ≤ 
        labelMachine.bound.eval ((inputBudget width).eval x)+2*width.eval x+5 := by
      have last := (finalState (hist e).1 _ (hist e).2).isLt
      have state := (bits (finalState (hist e).1 _ (hist e).2).val).trans (last.le.trans ((hs e).trans sx))
      have sz : (code (source w cv hist e)).length ≤ (inputBudget width).eval x := by
        have nb := (bits n).trans nx
        have ib := (bits e.1.val).trans (e.1.isLt.le.trans mx)
        have jb := (bits e.2.val).trans (e.2.isLt.le.trans nx)
        simp only [source,code,restCode,prodCode,pairBits_length,unaryCode,id_eq,List.length_replicate,
          retainedFinal,inputBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
          Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat]
        omega
      have clk := (initialized (source w cv hist e)).1.trans (Procedure.eval_nat_mono (p:=labelMachine.bound) sz)
      change ticks (source w cv hist e) ≤ labelMachine.bound.eval ((inputBudget width).eval x) at clk
      obtain ⟨l,r⟩ := ids e
      omega
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at sum
    have bound := sum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul mx nx))
    simp only [initPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    omega

#print axioms initialRegisters
end RestlessMatchings.NativeSolver.Binary.InitialLabels
