import SolverAudit.FitMarshal
import Proofs.RedrawRuntimeFitWords
import Mathlib.Data.List.OfFn

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime RedrawFit RedrawRegret Estimation

def ratWords (q : ℚ) : SignedPair := (decide (q.num < 0),q.num.natAbs.bits,q.den.bits)
theorem normalizedRat (q : ℚ) : normalizedValue (ratWords q)=q := by
  simp only [normalizedValue,ratWords,binaryValue_bits]
  change mkRat (intOfSign (intData q.num)) q.den=q
  rw [intOfSign_data,Rat.mkRat_eq_div,Rat.num_div_den]

private theorem evalWord (xs : List Bool) : binaryValue xs=RedrawRuntime.Binary.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [binaryValue,RedrawRuntime.Binary.value,ih]

private theorem readGrid {s : ℕ} (f : Fin s → Fin s → PairWords) (i j : Fin s) :
    readTable ([],[]) (List.ofFn (fun a => List.ofFn (f a))).flatten (i.val*s+j.val)=f i j := by
  let atIndex : Fin (s*s) → PairWords := fun k =>
    let a := finProdFinEquiv.symm k
    f a.1 a.2
  have castIndex (a b : Fin s) (h : a.val*s+b.val < s*s) :
      atIndex ⟨a.val*s+b.val,h⟩=f a b := by
    have hidx : (⟨a.val*s+b.val,h⟩ : Fin (s*s))=finProdFinEquiv (a,b) := by
      apply Fin.ext
      change a.val*s+b.val=b.val+s*a.val
      ring
    unfold atIndex
    rw [hidx,Equiv.symm_apply_apply]
  have grid := List.ofFn_mul atIndex
  simp only [castIndex] at grid
  rw [←grid]
  have idx := (finProdFinEquiv (i,j)).isLt
  change j.val+s*i.val < s*s at idx
  have hi : i.val*s+j.val < s*s := by simpa [Nat.mul_comm,Nat.add_comm] using idx
  simp only [readTable,List.headD_eq_head?_getD,List.head?_drop]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [castIndex]

private theorem listSize (w : ℕ) (xs : List PairWords)
    (hw : ∀ a ∈ xs, a.1.length ≤ w ∧ a.2.length ≤ w) :
    (listCode pairCode xs).length ≤ 1+xs.length*(8*w+16) := by
  induction xs with
  | nil => simp [listCode]
  | cons a xs ih =>
    have rest := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    obtain ⟨hn,hd⟩ := hw a List.mem_cons_self
    simp only [listCode_length_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      pairCode,prodCode,pairBits_length,id_eq]
    unfold pairCode at rest
    omega

private theorem paramSize (q : ℚ) : (signedPairCode (ratWords q)).length ≤ 8*scalarDigits q := by
  have bits (n : ℕ) : n.bits.length ≤ n.log2+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n
  have := bits q.num.natAbs
  have := bits q.den
  simp [signedPairCode,ratWords,prodCode,pairBits_length,Procedure.boolCode,scalarDigits]
  omega

noncomputable def sourceBudget : Polynomial ℕ := Polynomial.C 200*(Polynomial.X+1)^3
noncomputable def fitWork (g : Engine) : Polynomial ℕ := (execute g).bound.comp sourceBudget

theorem sourceSize {s w h : ℕ} (ρ p₀ : ℚ) (xs : List PairWords)
    (hr : scalarDigits ρ ≤ h) (hp : scalarDigits p₀ ≤ h) (hs : s ≤ h) (hw : w ≤ h)
    (hn : xs.length=s*s) (hb : ∀ p ∈ xs, p.1.length ≤ w+s+1 ∧ p.2.length ≤ w+s+1) :
    (srcCode (s,ratWords ρ,ratWords p₀,xs)).length ≤ sourceBudget.eval h := by
  have table := listSize (w+s+1) xs hb
  rw [hn] at table
  have pars := paramSize ρ
  have floor := paramSize p₀
  simp only [srcCode,paramsCode,prodCode,pairBits_length,unaryCode,List.length_replicate,
    sourceBudget,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
  have t := Nat.mul_le_mul (Nat.mul_le_mul hs hs) (show 8*(w+s+1)+16 ≤ 8*(2*h+1)+16 by omega)
  nlinarith [t,table]

def observedWords {s : ℕ} (x : Fin s) {q : ℕ} (ys : Steps (Fin s) q) :=
  RedrawRuntime.Binary.emitMatrix s.bits (List.ofFn fun i => List.ofFn fun j => (count i j x q ys).bits)

theorem observedSourceSize (s n T : ℕ) [NeZero s] (hn : 0 < n)
    (ρ p₀ : ℚ) (x : Fin s) (ys : Steps (Fin s) (executableCover n T).1)
    (h : ℕ) (hs : s ≤ h) (hw : 1+Nat.clog 2 (2*T) ≤ h) (hr : scalarDigits ρ ≤ h) (hp : scalarDigits p₀ ≤ h) :
    (srcCode (s,ratWords ρ,ratWords p₀,(observedWords x ys).1)).length ≤ sourceBudget.eval h := by
  let cs (i j : Fin s) := (count i j x (executableCover n T).1 ys).bits
  let f := RedrawRuntime.Binary.emittedCell cs
  let ds := (observedWords x ys).1
  obtain ⟨out,_,entry⟩ := RedrawRuntime.Binary.empiricalWordMatrix s n T hn x ys
  change ds=(List.ofFn (fun i => List.ofFn (f i))).flatten at out
  have len : ds.length=s*s := by
    rw [out,List.length_flatten]
    simp [List.map_ofFn,Function.comp_def]
  have width (p) (hp : p∈ds) :
      p.1.length ≤ 1+Nat.clog 2 (2*T)+s+1 ∧ p.2.length ≤ 1+Nat.clog 2 (2*T)+s+1 := by
    rw [out] at hp
    obtain ⟨row,inRows,inRow⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inRows
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp inRow
    exact (entry i j).2.2
  exact sourceSize ρ p₀ ds hr hp hs hw len width

/-- From the actual exploration-count words, the bit-stack program emits the
    same optimal-solution registers used to fit the learned model. Its clock
    is a single fixed polynomial in an upper bound for the source sizes. -/
theorem observedFitRun (g : Engine) (s n T : ℕ) [NeZero s] (hn : 0 < n)
    (ρ p₀ : ℚ) (x : Fin s) (ys : Steps (Fin s) (executableCover n T).1)
    (h : ℕ) (hs : s ≤ h) (hw : 1+Nat.clog 2 (2*T) ≤ h) (hr : scalarDigits ρ ≤ h) (hp : scalarDigits p₀ ≤ h) :
    let pair := observedWords x ys
    let src : Source := (s,ratWords ρ,ratWords p₀,pair.1)
    pair.2 ≤ RedrawRuntime.Binary.empiricalCopyBudget s (1+Nat.clog 2 (2*T)) ∧
    ticks g src ≤ (fitWork g).eval h ∧
    Runs (execute g).program (singletonStore (execute g).input (srcCode src))
      (singletonStore (execute g).output (solutionCode (g.result
        (Fintype.card (Row (Fin s)),Fintype.card (Var (Fin s)),
          fitTape ρ p₀ (uniformEmpirical x _ ys) (fitRows s) (fitCols s))))) (ticks g src) := by
  let cs (i j : Fin s) := (count i j x (executableCover n T).1 ys).bits
  let f := RedrawRuntime.Binary.emittedCell cs
  let ds := (observedWords x ys).1
  obtain ⟨out,time,entry⟩ := RedrawRuntime.Binary.empiricalWordMatrix s n T hn x ys
  change ds=(List.ofFn (fun i => List.ofFn (f i))).flatten at out
  have lookup (i j : Fin s) :
      fraction (readTable ([],[]) ds (i.val*s+j.val))=uniformEmpirical x _ ys i j := by
    rw [out,readGrid]
    simpa [fraction,evalWord,f,cs] using (entry i j).2.1
  obtain ⟨work,run⟩ := fitMachineRun g (ratWords ρ) (ratWords p₀) ds _ lookup
  rw [normalizedRat,normalizedRat] at run
  refine ⟨time,?_,run⟩
  have sized := observedSourceSize s n T hn ρ p₀ x ys h hs hw hr hp
  simpa [fitWork,Polynomial.eval_comp] using work.trans (Procedure.eval_nat_mono (p:=(execute g).bound) sized)

#print axioms observedFitRun
end RestlessMatchings.NativeSolver.Binary.FitMachine
