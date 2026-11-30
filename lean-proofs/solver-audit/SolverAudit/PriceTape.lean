import SolverAudit.PriceMarshal
import SolverAudit.MatrixTape
import SolverAudit.PriceInput

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming
open CostedLP Planning Planning.BPMRuntime

def coefficientColumn {s} : Option (Fin (s+1)) → LPColumn s
  | none => .price
  | some j => .state j

def objectiveWord {s} (j : Option (Fin (s+1))) : SignedPair :=
  if j.isNone then (true,[true],[true]) else (false,[],[true])

def priceTapeCells {s d R V} (b : ℕ) (m : LocalLP.Input (Fin (s+1)) (Fin d)) (q : ℚ)
    (rows : Option (Fin (s+1) × Fin d) ≃ Fin R) (cols : Option (Fin (s+1)) ≃ Fin V) :
    List (SignedPair × ℕ) :=
  lpInput (fun i j => matrixSignedInput b m q (rows.symm i) (coefficientColumn (cols.symm j)))
    (fun i => matrixSignedInput b m q (rows.symm i) .rhs) ++
      List.ofFn fun j => (objectiveWord (cols.symm j),6)

def assemblyBudget (s b : ℕ) :=
  let w := matrixFieldWidth s b+2
  matrixEntryBudget s w+32*w+20

private theorem ofListTable {A} {n} (xs : List A) (f : A → ℕ) (h : ∀ a∈xs,f a ≤ n) :
    (xs.map f).sum ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have first := h a List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The flat tape assembled from the physical row words has the exact order
expected by the native solver, including the rhs block and the objective. -/
theorem priceTapeCells_spec {s d R V b} (m : LocalLP.Input (Fin (s+1)) (Fin d)) (q : ℚ)
    (rows : Option (Fin (s+1) × Fin d) ≃ Fin R) (cols : Option (Fin (s+1)) ≃ Fin V)
    (hc : (Fraction.ofRat q).Fits b) (hr : ∀ i, (Fraction.ofRat (m.reward i)).Fits b)
    (hw : ∀ i j, (Fraction.ofRat (m.weight i j)).Fits b)
    (hf : ∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) (ha : ∀ t, m.age t ≤ 2^b) :
    let ls := priceTapeCells b m q rows cols
    let xs := ls.map Prod.fst
    let w := matrixFieldWidth s b+2
    xs.map normalizedValue = lpInput ((priceMatrix m q).submatrix rows.symm cols.symm)
      (priceRhs m q ∘ rows.symm) ++ List.ofFn (minimize none ∘ cols.symm) ∧
    xs.length=R*V+R+V ∧ fieldsFit w xs ∧ (ls.map Prod.snd).sum ≤ (R*V+R+V)*assemblyBudget s b := by
  intro ls xs w
  let raw := matrixSignedInput b m q
  have spec (r j) := matrixWordNormalized m q hc hr hw hf ha r j
  have entry (r col) : normalizedValue (raw r (coefficientColumn col)).1 = priceMatrix m q r col := by
    cases col with
    | none => exact (spec r .price).1
    | some k => exact (spec r (.state k)).1
  have obj (col : Option (Fin (s+1))) : normalizedValue (objectiveWord col) = minimize none col := by
    cases col <;> norm_num [objectiveWord,normalizedValue,minimize,intOfSign,binaryValue,Rat.mkRat_eq_div]
  have rhs (r) : normalizedValue (raw r .rhs).1 = priceRhs m q r := (spec r .rhs).1
  have len : ls.length = R*V+R+V := by
    simp [ls,priceTapeCells,lpInput,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.add_assoc]
  have fields (r j) : (raw r j).1.2.1.length ≤ w ∧ (raw r j).1.2.2.length ≤ w ∧
      (raw r j).2 ≤ assemblyBudget s b := by
    let a := (matrixWord b m q r j).1
    let sign := signedParts (Word.ofNat w (2^(matrixFieldWidth s b+1))) a
    obtain ⟨_,fit,_,mod,math⟩ := localMatrixBitCost s d b m q hc hr hw hf ha r j
    have cost := (signedParts_correct a _ mod fit).2.2
    change _ ∧ _ ∧ (matrixWord b m q r j).2+sign.2+4*w+5 ≤ _
    refine ⟨(wordCells_spec sign.1.2.1).2.le,(wordCells_spec sign.1.2.2).2.le,?_⟩
    change sign.2 ≤ 28*w+9 at cost
    change (matrixWord b m q r j).2 ≤ matrixEntryBudget s w at math
    change _ ≤ matrixEntryBudget s w+32*w+20
    omega
  have all (x) (mem : x∈ls) : x.1.2.1.length ≤ w ∧ x.1.2.2.length ≤ w ∧ x.2 ≤ assemblyBudget s b := by
    simp only [ls,priceTapeCells,lpInput,List.mem_append,List.mem_flatten,List.mem_ofFn] at mem
    rcases mem with ((⟨l,⟨i,rfl⟩,hl⟩|⟨i,rfl⟩)|⟨j,rfl⟩)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl; exact fields _ _
    · exact fields _ _
    · cases eq : cols.symm j <;> simp [objectiveWord,eq,w,assemblyBudget]
  refine ⟨?_,by simp [xs,len],?_,(ofListTable ls Prod.snd (fun _ h => (all _ h).2.2)).trans_eq (congrArg (· * _) len)⟩
  · simp [xs,ls,priceTapeCells,lpInput,List.map_ofFn,List.map_flatten,List.map_map,Function.comp_def,
      ← show raw = matrixSignedInput b m q from rfl,entry,rhs,obj]
    rfl
  · intro y hy
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hy
    exact ⟨(all x h).1,(all x h).2.1⟩

#print axioms priceTapeCells_spec
end RestlessMatchings.NativeSolver.Binary
