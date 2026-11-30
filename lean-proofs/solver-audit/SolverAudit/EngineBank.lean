import SolverAudit.GraphWords

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open Planning.BPMRuntime

def signedRegister (w : ℕ) (q : ℚ) : SignedPair :=
  (decide (q.num<0), wordCells (Word.ofNat w q.num.natAbs),wordCells (Word.ofNat w q.den))

noncomputable def signedRegisterProgram :
    P (prodCode unaryCode ratCode) signedPairCode (fun x => signedRegister x.1 x.2) := by
  let w := Procedure.first unaryCode ratCode
  let q := Procedure.second unaryCode ratCode
  let num := Procedure.ratNum.comp q
  let sg := Procedure.intSign.comp num
  let mag := wordProgram.comp (w.pair (Procedure.intAbs.comp num))
  let den := wordProgram.comp (w.pair (Procedure.ratDen.comp q))
  exact sg.pair (mag.pair den)

abbrev BankEnv := ℕ × ℕ × Solution
def bankEnvCode : BankEnv → List Bool := prodCode unaryCode (prodCode unaryCode solutionCode)
def signedBank (x : BankEnv) : List SignedPair :=
  (List.range x.2.1).map (fun i => signedRegister x.1 (readTable 0 x.2.2.1 i))

noncomputable def extractSignedBank : P bankEnvCode (listCode signedPairCode) signedBank := by
  let width := Procedure.first unaryCode (prodCode unaryCode solutionCode)
  let rest := Procedure.second unaryCode (prodCode unaryCode solutionCode)
  let size := (Procedure.first unaryCode solutionCode).comp rest
  let solution := (Procedure.second unaryCode solutionCode).comp rest
  let primals := (Procedure.first (listCode ratCode) (listCode ratCode)).comp solution
  let env := Procedure.second unaryCode bankEnvCode
  let index := Procedure.first unaryCode bankEnvCode
  let entry := read 0 index (primals.comp env)
  let field := signedRegisterProgram.comp ((width.comp env).pair entry)
  exact (Procedure.tabulate (f:= fun (x : BankEnv) i => signedRegister x.1 (readTable 0 x.2.2.1 i))
    (false,[],[]) field).comp (size.pair (Procedure.identity _))

abbrev BankOutput := Solution × List SignedPair
def bankCode : BankOutput → List Bool := prodCode solutionCode (listCode signedPairCode)
noncomputable def bankOutput (g : Engine) (x : RawWordRequest) : BankOutput :=
  let sol := g.result (normalizedInput x.2.2)
  (sol,signedBank (x.1,x.2.2.2.1,sol))

/-- Solve once, save both certified vectors, and scan the same returned
primal vector for the fixed-width words consumed by threshold extraction. -/
noncomputable def finalBank (g : Engine) : P rawWordCode bankCode (bankOutput g) := by
  let w := Procedure.first unaryCode (prodCode unaryCode rawInputCode)
  let args := Procedure.second unaryCode (prodCode unaryCode rawInputCode)
  let raw := (Procedure.second unaryCode rawInputCode).comp args
  let tail := (Procedure.second unaryCode (prodCode unaryCode (listCode signedPairCode))).comp raw
  let size := (Procedure.first unaryCode (listCode signedPairCode)).comp tail
  let result := (rawSolver g).comp raw
  let env := w.pair (size.pair result)
  let stored := (Procedure.second unaryCode solutionCode).comp (Procedure.second unaryCode (prodCode unaryCode solutionCode))
  exact (stored.pair extractSignedBank).comp env

noncomputable def bankClock (g : Engine) := (finalBank g).bound.comp (Polynomial.C 20*Polynomial.X)
noncomputable def bankTicks (g : Engine) (x : RawWordRequest) := ((finalBank g).runs x).choose

theorem bankTicks_spec (g : Engine) (w m d u : ℕ) (xs : List SignedPair) (fit : fieldsFit u xs) :
    let x := (w,0,m,d,xs)
    bankTicks g x ≤ (bankClock g).eval (encodingSize w 0 m d u xs) ∧
    Runs (finalBank g).program (singletonStore (finalBank g).input (rawWordCode x))
      (singletonStore (finalBank g).output (bankCode (bankOutput g x))) (bankTicks g x) := by
  obtain ⟨time,run⟩ := ((finalBank g).runs (w,0,m,d,xs)).choose_spec
  refine ⟨time.trans ?_,run⟩
  simpa [bankClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(finalBank g).bound) (rawWidth w 0 m d u xs fit).2)

def copySigned {w} (neg : Bool) (mag den : Word w) : EncodedFraction w × ℕ :=
  let (num,sub) := if neg then (Word.zero w).minus mag else (mag,0)
  (⟨num,den⟩,sub+2*w+4)

theorem copiedRegister (w : ℕ) (q : ℚ) :
    let out := copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)
    out.1 = encodeFraction w (Fraction.ofRat q) ∧ out.2 ≤ 15*w+6 := by
  obtain h := (Word.binaryArithmetic w (Word.zero w) (Word.ofNat w q.num.natAbs)).2.2.2.2.1
  by_cases neg : q.num<0 <;> simp [copySigned,encodeFraction,Word.ofInt,Fraction.ofRat,neg] <;> omega

theorem registerAt {w d : ℕ} (sol : Solution) (j : Fin d) :
    (signedBank (w,d,sol))[j.val]'(by simp [signedBank]) = signedRegister w (readTable 0 sol.1 j.val) := by
  simp [signedBank]

#print axioms bankTicks_spec
end RestlessMatchings.NativeSolver.Binary
