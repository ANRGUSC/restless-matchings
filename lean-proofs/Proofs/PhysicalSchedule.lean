import Statements.PhysicalSchedule
import Proofs.PhysicalPadding
import Proofs.BPMModel

namespace RestlessMatchings.PhysicalPadding
open Prediction Planning BPM BiasPerturbation
open scoped Classical
noncomputable section
variable {E U V : Type} [Fintype E] [DecidableEq E] {S : E → Type}
variable [∀ e, Fintype (S e)] [∀ e, DecidableEq (S e)]

private theorem read_agrees (xs ys : State S) (es : List E) :
    listRead xs es = listRead ys es ↔ ∀ e ∈ es, xs e = ys e := by
  induction es with
  | nil => simp [listRead]
  | cons e es ih =>
    change ((xs e,listRead xs es) : S e × Observations S es) = (ys e,listRead ys es) ↔ _
    simp [ih]

private theorem read_write (base : State S) (es : List E) (hn : es.Nodup) (xs : Observations S es) :
    listRead (nextLabel base (fun _ x => x) es xs) es = xs := by
  induction es with
  | nil => cases xs; rfl
  | cons e es ih =>
    rcases xs with ⟨x,xs⟩
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    simp only [nextLabel,listRead,Function.update_self]
    apply congrArg (Prod.mk x)
    apply Eq.trans _ (ih hn xs)
    exact (read_agrees _ _ _).mpr (fun j hj => Function.update_of_ne
      (show j ≠ e from fun h => he (h ▸ hj)) _ _)

private def tupleEquiv (base : State S) (M : Finset E) : Obs S M ≃ Observations S M.toList where
  toFun o := listRead (fill base M o) M.toList
  invFun xs := read M (nextLabel base (fun _ x => x) M.toList xs)
  left_inv o := by
    have rwit := read_write base M.toList M.nodup_toList (listRead (fill base M o) M.toList)
    funext i
    simpa [read,fill,i.property] using (read_agrees _ _ _).mp rwit i.val (by simpa using i.property)
  right_inv xs := by
    apply Eq.trans _ (read_write base M.toList M.nodup_toList xs)
    apply (read_agrees _ _ _).mpr
    intro e he
    have hm : e∈M := by simpa using he
    simp [fill,read,hm]

private noncomputable def atom {X : Type} (t y : X) : ℝ :=
  @ite ℝ (y=t) (Classical.propDecidable _) 1 0

private theorem product_atom (μ : (e : E) → Law (S e)) (w : Weights S)
    (hw : ∀ e f, (μ e).mean f = ∑ j, w e j*f j) (x : State S) (es : List E) :
    (productLaw μ es).mean (atom (listRead x es)) =
      (es.map (fun e => w e (x e))).prod := by
  classical
  induction es with
  | nil => simp [productLaw,Law.point,listRead,atom]
  | cons e es ih =>
    change (μ e).mean (fun s => (productLaw μ es).mean (fun ys =>
      atom (x e,listRead x es) (s,ys))) = _
    rw [hw]
    have head (s : S e) : (productLaw μ es).mean (fun ys =>
        atom (x e,listRead x es) (s,ys)) =
        if s=x e then (es.map (fun e => w e (x e))).prod else 0 := by
      by_cases h : s=x e
      · simpa only [atom,Prod.mk.injEq,h,true_and,if_true] using ih
      · simp [atom,h,Law.constant]
    simp [head,mul_ite]

/-- Product expectations indexed by the scheduler's chosen list equal the
explicit product probabilities of the filter's retained observation vectors. -/
theorem list_expectation (base : State S) (M : Finset E) (μ : (e : E) → Law (S e)) (w : Weights S)
    (hw : ∀ e f, (μ e).mean f = ∑ j, w e j*f j) (f : Observations S M.toList → ℝ) :
    (productLaw μ M.toList).mean f =
      ∑ o : Obs S M, observed w M o * f (listRead (fill base M o) M.toList) := by
  classical
  let eqv := tupleEquiv base M
  let ν := productLaw μ M.toList
  have reconstruct : f = fun y => ∑ o : Obs S M, f (eqv o)*atom (eqv o) y := by
    funext y
    obtain ⟨o,rfl⟩ := eqv.surjective y
    simp [atom,mul_ite,eqv.injective.eq_iff]
  change ν.mean f = _
  rw [congrArg ν.mean reconstruct,BPM.mean_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [ν.scale]
  change f (eqv o)*(productLaw μ M.toList).mean (atom
    (listRead (fill base M o) M.toList)) = observed w M o * f (eqv o)
  rw [product_atom μ w hw,← List.prod_toFinset _ M.nodup_toList,Finset.toList_toFinset,mul_comm]
  congr 1
  unfold observed
  have h (e : E) : (if he : e∈M then w e (o ⟨e,he⟩) else 1) =
      if e∈M then w e (fill base M o e) else 1 := by
    by_cases he : e∈M <;> simp [he,fill]
  simp_rw [h]
  simp

private theorem recorded {T : E → Type} (base : (e : E) → T e) (rec : (e : E) → S e → T e)
    (x : State S) (es : List E) (e : E) :
    nextLabel base rec es (listRead x es) e = if e∈es then rec e (x e) else base e := by
  induction es with
  | nil => simp [nextLabel,listRead]
  | cons j es ih =>
    by_cases he : e=j
    · subst e; simp [nextLabel,listRead]
    · simp [nextLabel,listRead,Function.update_of_ne he,he,ih]

private theorem beliefs_after {p : BPM.Prices S} {left : E → U} {right : E → V}
    (P : (e : E) → Matrix (S e) (S e) ℝ) (s : BPM.Schedule p left right) (z)
    (o : Obs S (s.choose z)) :
    tick P (posterior (scheduleBeliefs P z.val) (s.choose z) o) =
      scheduleBeliefs P (((scheduleController s).update z () o).val) := by
  rw [scheduleBeliefs,tick_ageBeliefs]
  apply congrArg (ageBeliefs P (fun _ _ => 0))
  funext e
  by_cases he : e∈s.choose z <;>
    simp [scheduleController,ageLabels,after,age,aged,updateAge,recorded,fill,he]

theorem physicalScheduleReward : PhysicalScheduleReward := by
  intro E U V _ _ S _ _ ch P _ stochastic rows p left right s n z
  let c := scheduleController s
  let w := scheduleBeliefs P
  have hr (y : Labels S) (e : E) (f : S e → ℝ) :
      (ch.predictive y e).mean f = ∑ j, w y e j*f j :=
    rows e (y e).1 (age y e) (Nat.succ_pos _) f
  have hm (y : Labels S) (e : E) : ∑ j, w y e j = 1 := by
    simpa only [Law.constant,mul_one] using (hr y e (fun _ => 1)).symm
  change productMean (w z.val) (physical P c ch.reward c.padded (fun _ _ => 0) n z) = _
  rw [filter_history P stochastic c ch.reward c.padded (fun _ _ => 0) n z (w z.val) (hm z.val)]
  change filtered P c ch.reward c.padded (fun _ _ => 0) n z (w z.val) = _
  induction n generalizing z with
  | zero => simp [filtered,productMean,blockReward]
  | succ n ih =>
    let M := s.choose z
    let f := fun xs => blockReward (s.model ch) (fun _ => ()) n
      ⟨after z.val M xs,s.after_valid z xs⟩
    change (∑ a : Unit, 1 * ((∑ e ∈ s.pad z, ∑ j, w z.val e j * ch.reward e j) +
      ∑ o : Obs S M, observed (w z.val) M o * filtered P c ch.reward c.padded (fun _ _ => 0) n
        (c.update z a o) (tick P (posterior (w z.val) M o)))) =
      (∑ e ∈ s.pad z, (ch.predictive z.val e).mean (ch.reward e)) +
        (productLaw (ch.predictive z.val) M.toList).mean f
    simp only [Fintype.sum_unique,one_mul]
    rw [list_expectation (fun e => (z.val e).1) M _ (w z.val) (hr z.val) f]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => (hr z.val e (ch.reward e)).symm
    · apply Finset.sum_congr rfl
      intro o _
      apply congrArg (_ * ·)
      change filtered P c ch.reward c.padded (fun _ _ => 0) n (c.update z () o)
        (tick P (posterior (scheduleBeliefs P z.val) M o)) = _
      rw [beliefs_after P s z o]
      exact ih (c.update z () o)

#print axioms physicalScheduleReward
end
end RestlessMatchings.PhysicalPadding
