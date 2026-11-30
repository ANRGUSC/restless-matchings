import SolverAudit.EngineDeploy

namespace RestlessMatchings.NativeSolver.Binary
open Planning Planning.BPMRuntime Planning.BPM Prediction BiasPerturbation

theorem word_value_injective {W : ℕ} : Function.Injective (@Word.value W) := by
  intro x y eq
  induction x with
  | nil => cases y; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases a <;> cases b <;> simp only [Word.value,Bool.toNat_true,Bool.toNat_false] at eq
      all_goals first | exact congrArg (Word.cons _) (ih (by omega)) | omega

theorem slotInput_eq {W} {x y : SlotInput W} (id : x.id=y.id) (age : x.age.value=y.age.value)
    (edge : x.edge=y.edge) : x=y := by
  obtain ⟨_,_,_⟩ := x
  obtain ⟨_,_,_⟩ := y
  congr 1 <;> first | exact id | exact edge | exact word_value_injective age

/-- The channel's observation word at each edge, with an empty field at
an idle edge. Every observed state is encoded at the fixed register width. -/
noncomputable def slotFeedback {e} {s : Fin e → ℕ} (W : ℕ) (es : List (Fin e))
    (obs : Observations (fun j => Fin (s j+1)) es) : Fin e → Option (Word W) :=
  nextLabel (fun _ => none) (fun _ x => some (Word.ofNat W x.val)) es obs

def refreshInput {W} (one cap : Word W) (old : SlotInput W) (feedback : Option (Word W)) :
    SlotInput W × ℕ :=
  let fresh := advanceCappedAge one cap old.age feedback.isSome
  (⟨feedback.getD old.id,fresh.1,old.edge⟩,fresh.2+4*W+6)

def refreshInputs {W} (one cap : Word W) :
    List (SlotInput W × Option (Word W)) → List (SlotInput W) × ℕ
  | [] => ([],1)
  | (old,feedback)::xs =>
    let word := refreshInput one cap old feedback
    let rest := refreshInputs one cap xs
    (word.1::rest.1,word.2+rest.2+3)

private theorem semantics {e W} {s : Fin e → ℕ} (z : Labels (fun j => Fin (s j+1)))
    (es : List (Fin e)) (obs : Observations (fun j => Fin (s j+1)) es) (j : Fin e) :
    let new := nextLabel (aged z) (fun _ x => (x,0)) es obs j
    let fb := slotFeedback W es obs j
    fb.getD (Word.ofNat W (z j).1.val) = Word.ofNat W new.1.val ∧
      (if fb.isSome then 1 else age z j+1) = new.2+1 := by
  induction es with
  | nil => simp [slotFeedback,nextLabel,aged,age]
  | cons i es ih =>
    obtain ⟨v,tail⟩ := obs
    by_cases eq : j=i
    · subst i; simp [slotFeedback,nextLabel]
    · simp only [slotFeedback,nextLabel,Function.update_of_ne eq]
      exact ih tail

private theorem materialized {W I} (one cap : Word W) (xs : List I) (old : I → SlotInput W)
    (feedback : I → Option (Word W)) (bound : ∀ i,(refreshInput one cap (old i) (feedback i)).2 ≤ 28*W+16) :
    let result := refreshInputs one cap (xs.map fun i => (old i,feedback i))
    result.1=xs.map (fun i => (refreshInput one cap (old i) (feedback i)).1) ∧
      result.2 ≤ 1+xs.length*(28*W+19) := by
  induction xs with
  | nil => simp [refreshInputs]
  | cons i xs ih =>
    simp only [List.map_cons,refreshInputs,List.length_cons,ih.1,Nat.succ_mul]
    exact ⟨trivial,by linarith only [ih.2,bound i]⟩

/-- Consume one feedback field per edge and update the complete register
list. Its values represent the actual next state, including saturated
ages at idle edges. -/
theorem refreshSlot {e W} {s : Fin e → ℕ} (one cap : Word W) (ho : one.value=1)
    (hc : 0 < cap.value) (z : Labels (fun j => Fin (s j+1))) (es : List (Fin e))
    (obs : Observations (fun j => Fin (s j+1)) es)
    (old : Fin e → SlotInput W)
    (ids : ∀ j, (old j).id=Word.ofNat W (z j).1.val)
    (ages : ∀ j, (old j).age.value=min (age z j) cap.value) :
    let fb := slotFeedback W es obs
    let xs := refreshInputs one cap (List.ofFn fun j => (old j,fb j))
    let next := fun j => (refreshInput one cap (old j) (fb j)).1
    xs.1=List.ofFn next ∧ xs.2 ≤ 1+e*(28*W+19) ∧
      let updated := nextLabel (aged z) (fun _ x => (x,0)) es obs
      ∀ j, (next j).id=Word.ofNat W ((updated j).1.val) ∧
        (next j).age.value=min (age updated j) cap.value ∧ (next j).edge=(old j).edge := by
  intro fb xs next
  have step (j) := (labelAccessCost W one cap ho hc).2 (fb j).isSome (old j).age (age z j) (ages j)
  have built := materialized one cap (List.finRange e) old fb (fun j => by
    change (advanceCappedAge one cap (old j).age (fb j).isSome).2+4*W+6 ≤ _
    have le := (step j).2
    omega)
  simp only [List.finRange,List.map_ofFn,List.length_ofFn,Function.comp_def] at built
  refine ⟨built.1,built.2,?_⟩
  intro updated j
  have rule := semantics (W:=W) z es obs j
  refine ⟨?_,(step j).1.trans (congrArg (fun n => min n cap.value) rule.2),rfl⟩
  change (fb j).getD (old j).id = _
  rw [ids]; exact rule.1

/-- A clearing queue cell holds the designated edge and its stored state
table. After that edge is observed, the bad-state flag advances the queue.
The table is the same one used in regular matching slots. -/
def clearHead {W} (one : Word W) (edge : MatchingCost.Edge)
    (table : List (StoredState W)) (observed : Word W) : MatchingCost.Edge × Bool × ℕ :=
  let row := resolvedSlotRow one observed one edge table
  (edge,!row.1.negative,row.2+2*W+5)

theorem clearHead_spec {e W} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (rows : ∀ j, SolvedEdge (K j)) (one : Word W) (ho : one.value=1)
    (j : Fin e) (edge : MatchingCost.Edge) (x : Fin (s j+1)) (w : stateWidth (s j) (rows j).bits ≤ W)
    (valid : x.val < 2^W) :
    let out := clearHead one edge (savedEdgeTable W (rows j)).1 (Word.ofNat W x.val)
    out.1=edge ∧ out.2.1=isBad (pricesFromLP rows) j x ∧
      out.2.2 ≤ 7*W+18+(s j+2)*(20*W+12) := by
  obtain ⟨_,_,_,neg,_,charge⟩ := (readSolvedPlan (s j) (d j) (K j) (rows j) W w).2 x one
    (Word.ofNat W x.val) one edge ho (fromNat_exact valid)
  refine ⟨rfl,?_,by dsimp only [clearHead]; omega⟩
  dsimp only [clearHead]
  rw [neg]
  by_cases lt : (K j).drift (fun k => (normalizedPotential (rows j).potential k:ℝ)) x < 0
  · simp [isBad,pricesFromLP,lt,not_le.mpr lt]
  · simp [isBad,pricesFromLP,lt,le_of_not_gt lt]

end RestlessMatchings.NativeSolver.Binary
