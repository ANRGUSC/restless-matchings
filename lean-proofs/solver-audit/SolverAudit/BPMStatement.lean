import SolverAudit.EngineExactPrices
import SolverAudit.BPMQueue
import Statements.BPMOrderReward
import Proofs.GraphInputTape
import Statements.CorrectedBPM

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime Planning.BPM CorrectedPricing
open scoped BigOperators

/-- Each vertex has a fixed binary name. Current state labels and capped
ages are the input registers of the per-slot algorithm. -/
def vertexName (W : ℕ) {n} (i : Fin n) := wordCells (Word.ofNat W i.val)

def labelInput {u v e} {s : Fin e → ℕ} (W : ℕ) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (z : Labels (fun j => Fin (s j+1))) (j : Fin e) : SlotInput W :=
  ⟨Word.ofNat W (z j).1.val, Word.ofNat W (min (age z j) (2^W-1)),
    vertexName W (left j),vertexName W (right j)⟩

noncomputable def feedbackClock (b B : Polynomial ℕ) : Polynomial ℕ :=
  let W := (X+1)*(3*(b+B)+2)+5*(b+B)+4+X+2
  1+X*(28*W+19)+7*W+18+(X+2)*(20*W+12)

noncomputable def initialQueueClock (b B : Polynomial ℕ) : Polynomial ℕ :=
  let W := (X+1)*(3*(b+B)+2)+5*(b+B)+4+X+2
  2+X*(3*W+(X+1)*(W+4)+8)+X*(4*W+5)

/-- At a nonempty clearing queue, designate the head, read its saved
bad-state flag after observing it, and refresh the virtual history.
The head is removed exactly when the designated model removes it. -/
def ClearingSlotCost {u v e} {s d : Fin e → ℕ} {K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))}
    (W : ℕ) (left : Fin e → Fin u) (right : Fin e → Fin v) (rows : ∀ j, SolvedEdge (K j)) (budget : ℕ) : Prop :=
  ∀ (z : Labels (fun j => Fin (s j+1))) (j : Fin e) (x : Fin (s j+1)),
    let inputs := labelInput W left right z
    let flag := clearHead (Word.ofNat W 1) (inputs j).edge (savedEdgeTable W (rows j)).1 (Word.ofNat W x.val)
    let fb := slotFeedback W [j] (x,())
    let next := refreshInputs (Word.ofNat W 1) (Word.ofNat W (2^W-1)) (List.ofFn fun k => (inputs k,fb k))
    flag.1 = (vertexName W (left j),vertexName W (right j)) ∧ flag.2.1=isBad (pricesFromLP rows) j x ∧
      next.1=List.ofFn (labelInput W left right (clearingUpdate z j x)) ∧ flag.2.2+next.2 ≤ budget

/-- Uniform polynomial bit costs for exactly the scheduler appearing in the
reward inequality. Input length is measured on the explicit graph tables.
The program includes endpoint addition, complete primal extraction, stored
state tables and physical matching selection. -/
def ExecutableBPM (g : Engine) (calls : g.Calls) (setupTime slotTime : Polynomial ℕ) : Prop :=
  ∀ {A : Type} [Nonempty A] (u v e : ℕ) (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (ch : Channels (Fin e) (fun j => Fin (s j+1)))
    (data : ∀ j, RationalEndpoints (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (acts : A → Finset (Fin e)), Represents K ch → (∀ x, Matching left right (acts x)) →
    ∃ unit : ∀ j i, (data j).model.reward i ≤ 1,
    let a := fun j => exactLayout (data j) (unit j)
    let tape := graphInputTape left right (fun j => (data j).model)
    let h := tape.length
    let pre := exactBinaryTable g calls tape left right a
    let E := engineEnvelope g exactPrecisionPolynomial
    let b := E.queryWidth.eval h
    let B := E.outputWidth.eval h
    let W := PriceLayout.finalWidth h b B
    ∃ π : Fin (u+v) → ℚ,
      pre.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (π i)) ∧
      ∃ lo : ∀ i, 0 ≤ π i,
      let L := fun i : Fin u => π (i.castAdd v)
      let R := fun i : Fin v => π (i.natAdd u)
      let q := fun j => L (left j)+R (right j)
      ∃ rows : ∀ j, SolvedEdge (K j),
        (∀ j, (rows j).model=(a j).model ∧ (rows j).c=q j ∧
          (rows j).excess=((a j).answer g calls (q j) (add_nonneg (lo _) (lo _))).x none ∧
          ∀ i, (rows j).potential i=((a j).answer g calls (q j) (add_nonneg (lo _) (lo _))).x (some i)) ∧
        let p := pricesFromLP rows
        let tables := storeGraphTables (List.ofFn fun j => savedEdgeTable W (rows j))
        let queue := prepareClearingQueue (List.ofFn (queueKeys W left right)) tables.1
        let order := (List.finRange e).filter fun j => decide (0<p.w j)
        queue.1=order.map (savedQueueCell (W:=W) rows left right) ∧
        pre.2+((∑ j, (PriceLayout.endpointTicks (L (left j)) (R (right j))+(a j).finalPass g b B (q j)))+
          tables.2)+queue.2 ≤ setupTime.eval h ∧
        residualNorm left right p.w (fun i => (L i:ℝ)) (fun i => (R i:ℝ)) = 0 ∧
        ∃ sched : Schedule p left right,
          RewardFactor ch acts p sched 3 ∧ RewardFromQueue ch acts p sched 3 order ∧
          ClearingSlotCost W left right rows (slotTime.eval h) ∧
          ∀ z : {z // p.Valid left right z},
            let inputs := labelInput W left right z.val
            let out := deploySlot (Word.ofNat W 1) (List.ofFn inputs) tables.1
            out.1.toFinset=(sched.choose z).image (fun j => (inputs j).edge) ∧
              ∀ obs : Prediction.Observations _ (sched.choose z).toList,
                let fb := slotFeedback W (sched.choose z).toList obs
                let next := refreshInputs (Word.ofNat W 1) (Word.ofNat W (2^W-1))
                  (List.ofFn fun j => (inputs j,fb j))
                next.1=List.ofFn (labelInput W left right (after z.val (sched.choose z) obs)) ∧
                  out.2+next.2 ≤ slotTime.eval h

def NativeBPMStatement : Prop :=
  CorrectedBPMReward ∧ ∃ (g : Engine) (calls : g.Calls) (pre slot : Polynomial ℕ), ExecutableBPM g calls pre slot

end RestlessMatchings.NativeSolver.Binary
