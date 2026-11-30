import SolverAudit.LearnerExplore
import Proofs.RedrawRuntimeCover
import Proofs.RedrawRuntimeLabels

namespace RestlessMatchings.NativeSolver
open Polynomial Planning.BPMRuntime RedrawRuntime RedrawRegret MainRegret Prediction

abbrev CounterTape := List RedrawRuntime.Binary.CounterCell
abbrev Buffer := Option (List Bool) × CounterTape

/-- A missing observation leaves the cell alone. The first value in the
block starts its buffer. Every subsequent value increments one transition. -/
def recordFeedback (key : MatchingCost.Edge) (feedback : List (MatchingCost.Edge × List Bool))
    (old : Buffer) : Buffer × ℕ :=
  let seen := Labels.rowLookup key feedback
  match seen.1 with
  | none => (old,seen.2+2)
  | some next =>
    let update := match old.1 with
      | none => (old.2,1)
      | some prev => RedrawRuntime.Binary.observe prev next old.2
    ((some next,update.1),seen.2+update.2+next.length+4)

def blockFeedback {m n} [NeZero n] (hmn : m ≤ n) (block : Fin n)
    (s : MainRegret.Edge m n → ℕ) (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1)) :=
  (List.finRange m).map fun i => ((i.val.bits,(Regret.channel hmn i block).val.bits),(state i).val.bits)

def blockSample {m n} [NeZero n] (hmn : m ≤ n) (block : Fin n)
    (s : MainRegret.Edge m n → ℕ) (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
    (e : MainRegret.Edge m n) : Option (Fin (s e+1)) :=
  match e with
  | (i,j) => if h : Regret.channel hmn i block=j then some (h ▸ state i) else none

noncomputable def recorderPolynomial : Polynomial ℕ :=
  exploreSlotPolynomial+2+X^2*(3+(2*X+4)*X+X+7)

theorem blockRecorder {m n S R T : ℕ} [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) (block : Fin n)
    (s : MainRegret.Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
    (old : ∀ e, Option (Fin (s e+1))) (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ)
    (hc : ∀ e i j, c e i j ≤ (executableCover n T).1) :
    let x := learnerInputSize m n S R T ρ p₀
    let w := x+2
    let output := assignmentWords (Word.ofNat w n) (Word.ofNat w block.val)
      ((List.finRange m).map fun j => Word.ofNat w j.val)
    let feedback := blockFeedback hmn block s state
    let seen := blockSample hmn block s state
    let pair := fun e => (old e).bind fun i => (seen e).map fun j => (i,j)
    let result := fun e : MainRegret.Edge m n => recordFeedback (e.1.val.bits,e.2.val.bits) feedback
      ((old e).map (fun j => j.val.bits),RedrawRuntime.Binary.countTable (c e))
    output.1.map Word.value=(List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
    (∀ e, (result e).1.1=((seen e).or (old e)).map (fun j => j.val.bits) ∧
      (result e).1.2=RedrawRuntime.Binary.countTable (fun i j => c e i j+if pair e=some (i,j) then 1 else 0)) ∧
    output.2+1+(∑ e, ((result e).2+3)) ≤ recorderPolynomial.eval x := by
  intro x w output feedback seen pair result
  have dims : m ≤ x ∧ n ≤ x ∧ S ≤ x := by dsimp only [x,learnerInputSize]; omega
  have bitInj {k} : Function.Injective (fun i : Fin k => i.val.bits) := by
    intro a b eqn; apply Fin.ext
    simpa only [RedrawRuntime.Binary.bitval] using congrArg RedrawRuntime.Binary.value eqn
  let key := fun e : MainRegret.Edge m n => (e.1.val.bits,e.2.val.bits)
  have nodup : (feedback.map Prod.fst).Nodup := by
    simp only [feedback,blockFeedback,List.map_map]
    apply (List.nodup_finRange m).map
    intro i j eqn
    exact bitInj (congrArg Prod.fst eqn)
  have returned (e : MainRegret.Edge m n) :
      (Labels.rowLookup (key e) feedback).1=(seen e).map (fun i => i.val.bits) := by
    rcases e with ⟨i,j⟩
    by_cases eqn : Regret.channel hmn i block=j
    · subst j
      simp only [seen,blockSample,dif_pos rfl,Option.map_some]
      apply Labels.lookupMember _ _ _ nodup
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · simp only [seen,blockSample,dif_neg eqn,Option.map_none]
      cases h : (Labels.rowLookup (key (i,j)) feedback).1 with
      | none => rfl
      | some a =>
        have mem := (Labels.lookupSome (key (i,j)) feedback).mp (by rw [h]; rfl)
        simp only [feedback,blockFeedback,List.map_map,List.mem_map] at mem
        obtain ⟨k,_,same⟩ := mem
        have kj : k=i := bitInj (congrArg Prod.fst same)
        subst k
        exact False.elim (eqn (bitInj (congrArg Prod.snd same)))
  have keys {k} (i : Fin k) : i.val.bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (i.isLt.trans Nat.lt_two_pow_self)
  have base := (explorationAt m n S R T hmn ρ p₀).1 block
  obtain ⟨counts,baseTime⟩ := base.2 s hs c hc pair
  let extra := 3+(2*x+4)*x+x+7
  have each (e : MainRegret.Edge m n) :
      (result e).1.1=((seen e).or (old e)).map (fun j => j.val.bits) ∧
      (result e).1.2=(streamCounts s c pair e).1 ∧
      (result e).2 ≤ (streamCounts s c pair e).2+extra := by
    have work := Labels.lookupCost (key e) feedback x ((keys e.1).trans dims.1) ((keys e.2).trans dims.2.1)
    have length : feedback.length=m := by simp [feedback,blockFeedback]
    rw [length] at work
    have limit := work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*x+4) dims.1) 1)
    change ((recordFeedback (key e) feedback _).1.1=_) ∧ _ ∧ _
    dsimp only [result,recordFeedback]
    have got := returned e
    change (Labels.rowLookup (e.1.val.bits,e.2.val.bits) feedback).1 = _ at got
    change (Labels.rowLookup (e.1.val.bits,e.2.val.bits) feedback).2 ≤ 1+(2*x+4)*x at limit
    dsimp only [key]
    cases se : seen e with
    | none =>
      cases oe : old e <;>
        simp [got,se,oe,pair,streamCounts,recordFeedback,extra] <;> omega
    | some j =>
      have lengthJ := (keys j).trans ((hs e).trans dims.2.2)
      cases oe : old e <;>
        simp [got,se,oe,pair,streamCounts,recordFeedback,extra] <;> omega
  refine ⟨base.1,fun e => ⟨(each e).1,(each e).2.1.trans (counts e)⟩,?_⟩
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => Nat.add_le_add_right (each e).2.2 3)
  simp_rw [show ∀ e, (streamCounts s c pair e).2+extra+3=(streamCounts s c pair e).2+3+extra by intro e; omega] at sums
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at sums
  have cap : m*n≤x^2 := by rw [pow_two]; exact Nat.mul_le_mul dims.1 dims.2.1
  have overflow := Nat.mul_le_mul_right extra cap
  change 1+(∑ e, ((streamCounts s c pair e).2+3))+output.2 ≤ exploreSlotPolynomial.eval x at baseTime
  simp only [recorderPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change _ ≤ exploreSlotPolynomial.eval x+2+x^2*extra
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at baseTime ⊢
  omega

#print axioms blockRecorder

/-- The path of consecutive observations of each edge supplies exactly
the binary cells subsequently marshalled by the native fitting machine. -/
theorem recordedHistory {m n q : ℕ} (s : MainRegret.Edge m n → ℕ)
    (hist : Data (fun e => Fin (s e+1)) q) (e : MainRegret.Edge m n) :
    RedrawRuntime.Binary.observePath (RedrawRuntime.Binary.countTable (fun _ _ : Fin (s e+1) => 0))
      (hist e).1 q (hist e).2 =
        (RedrawRuntime.Binary.keys (s e+1)).map fun k =>
          RedrawRuntime.Binary.CounterCell.mk k.1.val.bits k.2.val.bits (observedCounts hist e k.1 k.2) :=
  RedrawRuntime.Binary.onlineCountUpdates.1 _ q _ _

def RecordedExploration (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) : Prop :=
  ExplorationAt m n S R T hmn ρ p₀ ∧
  ∀ (block : Fin n) (s : MainRegret.Edge m n → ℕ), (∀ e, s e+1 ≤ S) →
  ∀ (state : ∀ i, Fin (s (i,Regret.channel hmn i block)+1))
    (old : ∀ e, Option (Fin (s e+1))) (c : ∀ e, Fin (s e+1) → Fin (s e+1) → ℕ),
    (∀ e i j, c e i j ≤ (executableCover n T).1) →
    let x := learnerInputSize m n S R T ρ p₀
    let output := assignmentWords (Word.ofNat (x+2) n) (Word.ofNat (x+2) block.val)
      ((List.finRange m).map fun j => Word.ofNat (x+2) j.val)
    let feedback := blockFeedback hmn block s state
    let seen := blockSample hmn block s state
    let pair := fun e => (old e).bind fun i => (seen e).map fun j => (i,j)
    let result := fun e : MainRegret.Edge m n => recordFeedback (e.1.val.bits,e.2.val.bits) feedback
      ((old e).map (fun j => j.val.bits),RedrawRuntime.Binary.countTable (c e))
    output.1.map Word.value=(List.finRange m).map (fun i => (Regret.channel hmn i block).val) ∧
    (∀ e, (result e).1.1=((seen e).or (old e)).map (fun j => j.val.bits) ∧
      (result e).1.2=RedrawRuntime.Binary.countTable (fun i j => c e i j+if pair e=some (i,j) then 1 else 0)) ∧
    output.2+1+(∑ e, ((result e).2+3)) ≤ recorderPolynomial.eval x

theorem recordedExploration (m n S R T : ℕ) [NeZero n] (hmn : m ≤ n) (ρ p₀ : ℚ) :
    RecordedExploration m n S R T hmn ρ p₀ :=
  ⟨explorationAt _ _ _ _ _ hmn _ _,fun b s hs states prev counts bound =>
    blockRecorder hmn ρ p₀ b s hs states prev counts bound⟩

#print axioms recordedExploration
end RestlessMatchings.NativeSolver
