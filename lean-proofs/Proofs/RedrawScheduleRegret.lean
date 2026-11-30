import Statements.RedrawScheduleRegret
import Proofs.RedrawRegret
import Proofs.BPMTrueSlot

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM BiasPerturbation Estimation
open scoped BigOperators
noncomputable section

private theorem mean_swap {I J : Type} [Fintype I] (μ : Law I) (ν : Law J) (f : I → J → ℝ) :
    μ.mean (fun i => ν.mean (f i)) = ν.mean (fun j => μ.mean (fun i => f i j)) := by
  classical
  let w := fun i : I => probability μ (· = i)
  have expand (g : I → ℝ) : μ.mean g = ∑ i, w i * g i := by
    have reconstruct : g = fun y => ∑ i, g i * indicator (· = i) y := by
      funext y
      simp [indicator,mul_ite]
    rw [congrArg μ.mean reconstruct, mean_sum]
    simp only [μ.scale,w,probability,mul_comm]
  calc
    _ = ∑ i, w i * ν.mean (f i) := expand _
    _ = ∑ i, ν.mean (fun j => w i * f i j) :=
      Finset.sum_congr rfl (fun i _ => (ν.scale _ _).symm)
    _ = ν.mean (fun j => ∑ i, w i * f i j) := (mean_sum ν Finset.univ _).symm
    _ = _ := congrArg ν.mean (funext fun j => (expand (fun i => f i j)).symm)

private def expectAfter {E : Type} [DecidableEq E] {S V : E → Type} (μ : (e : E) → Law (S e))
    (base : (e : E) → V e) (rec : (e : E) → S e → V e) (l : List E)
    (f : ((e : E) → V e) → ℝ) :=
  (productLaw μ l).mean (fun obs => f (nextLabel base rec l obs))

private theorem perm_after {E : Type} [DecidableEq E] {S V : E → Type} [∀ e, Fintype (S e)]
    (μ : (e : E) → Law (S e)) (base : (e : E) → V e) (rec : (e : E) → S e → V e)
    {l₁ l₂ : List E} (hp : l₁.Perm l₂) (hd : l₁.Nodup) (f : ((e : E) → V e) → ℝ) :
    expectAfter μ base rec l₁ f = expectAfter μ base rec l₂ f := by
  induction hp generalizing f with
  | nil => rfl
  | cons i hp ih =>
    change (μ i).mean (fun x => expectAfter μ base rec _ (fun z => f (Function.update z i (rec i x)))) = _
    exact congrArg (μ i).mean (funext fun x => ih hd.tail _)
  | swap i j l =>
    by_cases hij : i = j
    · subst j; rfl
    · change (μ j).mean (fun y => (μ i).mean (fun x =>
        expectAfter μ base rec l (fun z => f (Function.update (Function.update z i (rec i x)) j (rec j y)))) ) = _
      rw [mean_swap]
      simp only [Function.update_comm hij]
      rfl
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hd f).trans (ih₂ (h₁.nodup_iff.mp hd) f)

private def covered {E : Type} {S : E → Type} (z : Labels S) : (e : E) → Label (S e) :=
  fun e => .seen (z e).1 ((z e).2+1)

private theorem covered_after {E : Type} [DecidableEq E] {S : E → Type} (b : Labels S)
    (l : List E) (obs : Observations S l) :
    covered (nextLabel b (fun _ x => (x,0)) l obs) =
      nextLabel (covered b) (fun _ x => Label.seen x 1) l obs := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rcases obs with ⟨x,xs⟩
    funext e
    by_cases he : e = i
    · subst e; simp [nextLabel,covered]
    · simpa only [nextLabel, covered, Function.update_of_ne he] using congrFun (ih xs) e

private theorem nodup_edges {m n : ℕ} (a : Assignment m n) : (edgeList a).Nodup :=
  (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.fst h)

private theorem score_covered {m n : ℕ} {S : Edge m n → Type} [∀ e, Fintype (S e)]
    (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (h : ((e : Edge m n) → Label (S e)) → ℝ)
    (z : Labels S) (a : Assignment m n) :
    score ((trueChannels P r hr).model assignmentEdges) (fun z => h (covered z)) z a =
      score (informationModel (design prior r) P) h (covered z) a := by
  let μ := fun e => predict (P e) (Law.point (z e).1) (age z e)
  let M := assignmentEdges a
  let l := edgeList a
  have hperm : M.toList.Perm l := List.toFinset_toList (nodup_edges a)
  apply congrArg₂ (· + ·)
  · change (∑ e ∈ M, (μ e).mean (r e)) = (l.map (fun e => (μ e).mean (r e))).sum
    rw [← Finset.sum_map_toList]
    exact (hperm.map _).sum_eq
  · change (productLaw μ M.toList).mean (fun obs => h (covered
        (nextLabel (aged z) (fun _ x => (x,0)) M.toList obs))) =
      expectAfter μ (covered (aged z)) (fun _ x => Label.seen x 1) l h
    simp only [covered_after]
    exact perm_after μ (covered (aged z)) _ hperm M.nodup_toList h

private def coveredSolution {m n : ℕ} {S : Edge m n → Type} [∀ e, Fintype (S e)]
    (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (sp : Solution (informationModel (design prior r) P)) :
    Solution ((trueChannels P r hr).model assignmentEdges) where
  gain := sp.gain
  bias z := sp.bias (covered z)
  select z := sp.select (covered z)
  upper z a := (score_covered P prior r hr sp.bias z a).trans_le (sp.upper _ _)
  attain z := (sp.attain _).trans (score_covered P prior r hr sp.bias z _).symm

private theorem assignment_matching {m n : ℕ} (a : Assignment m n) :
    Matching Prod.fst Prod.snd (assignmentEdges a) := by
  have identify (e : Edge m n) (he : e ∈ assignmentEdges a) : e.2 = a e.1 := by
    have hh : e ∈ (List.finRange m).map (fun i => (i,a i)) := List.mem_toFinset.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    rfl
  constructor
  · intro x hx y hy heq
    exact Prod.ext heq (by rw [identify x hx,identify y hy,heq])
  · intro x hx y hy heq
    exact Prod.ext (a.injective (by rw [← identify x hx,← identify y hy]; exact heq)) heq

private theorem matching_card {m n : ℕ} {M : Finset (Edge m n)}
    (hm : Matching Prod.fst Prod.snd M) : M.card ≤ m := by
  have h := Finset.card_le_card_of_injOn (s := M) (t := Finset.univ) Prod.fst
    (fun _ _ => Finset.mem_univ _) (fun x hx y hy heq => hm.1 x hx y hy heq)
  simpa using h

/-- The corrected charged-reward potential has bounded range, even though
the true virtual history records arbitrarily long idle ages. -/
theorem schedule_potential_span {m n : ℕ} {S : Edge m n → Type} {ch : Channels (Edge m n) S}
    {p₀ ξ : ℝ} (f : FittedSchedule ch p₀ ξ) (hp : 0 < p₀) :
    SpanAtMost (fun y : ReadyState f => globalPotential (f.price.lowerLocal ch) y.val)
      ((Fintype.card (Edge m n) : ℝ)*(2+2/p₀)) := by
  let p := f.price
  have hlocal (e : Edge m n) (x y : S e × ℕ) : p.lowerLocal ch e x - p.lowerLocal ch e y ≤ 2+2/p₀ := by
    by_cases hw : 0 < p.w e
    · let t := p.threshold e x.1
      let t' := p.threshold e y.1
      let μ := ch.row e x.1 t
      have hbound (k) : p.v e k ≤ p.v e y.1 + 1/p₀ := by
        linarith only [(abs_le.mp (f.bias_span e hw k y.1)).2]
      have hmean := μ.mono _ _ hbound
      rw [μ.constant] at hmean
      have hplay := f.rules.tight e x.1 hw
      have hdrift := f.rules.model_drift e x.1 t (f.rules.threshold_pos _ _)
      change μ.mean (p.v e) - p.v e x.1 = p.factor e x.1 t * p.drift e x.1 at hdrift
      change f.left e.1 + f.right e.2 + (t:ℝ)*p.w e =
        ch.reward e x.1 + p.factor e x.1 t * p.drift e x.1 at hplay
      have hmx := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (min_le_right (x.2+1) t) : ((min (x.2+1) t : ℕ):ℝ) ≤ t) hw.le
      have hymin : 1 ≤ min (y.2+1) t' := le_min (Nat.succ_pos _) (f.rules.threshold_pos e y.1)
      have hmy := mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ (min (y.2+1) t':ℕ) by exact_mod_cast hymin) hw.le
      simp only [Prices.lowerLocal,if_pos hw]
      change p.v e x.1 + p.w e * (↑(min (x.2+1) t)-1) - ch.reward e x.1 -
        (p.v e y.1 + p.w e * (↑(min (y.2+1) t')-1) - ch.reward e y.1) ≤ _
      simp only [div_eq_mul_inv] at hmean ⊢
      linarith only [hmean,hplay,hdrift,hmx,hmy,f.left_nonneg e.1,f.right_nonneg e.2,
        (ch.bounded e y.1).2,hw.le, inv_nonneg.mpr hp.le]
    · simp only [Prices.lowerLocal,if_neg hw,sub_self]; positivity
  intro x y
  change (∑ e, p.lowerLocal ch e (x.val e)) - (∑ e, p.lowerLocal ch e (y.val e)) ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hlocal e _ _)).trans_eq (by simp; ring)

theorem scheduledRedrawRegret : ScheduledRedrawRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q c hD P prior r fit p₀ ρ δ ξ hp hρ hρ' hδ hδ' hξ
    hrow hdiam hr hproj htime
  dsimp only
  intro hq sp v hspan hosc f Y clear start hrem hh hpay
  let A := trueChannels P r hr
  let Q := fun ω => fittedChannels (fit ω) r hr c
  let Λ := (1-ρ)⁻¹
  let E := (Fintype.card (Edge m n):ℝ)
  let φ := fun ω (w : ReadyState (f ω)) => globalPotential ((f ω).price.lowerLocal (Q ω)) w.val
  apply learnedBlockRegret m n hmn S D T q c hD P prior r fit p₀ ρ δ ξ hp hρ hρ' hδ hδ'
    hξ hrow hdiam hr hproj htime hq sp v hspan Y (fun ω => ReadyState (f ω)) clear start
    (fun ω => (f ω).selector.model A) φ hrem hh hpay
  · intro ω w
    exact Finset.sum_nonneg (fun e _ => (mean_unit (A.predictive w.val e) (hr e)).1)
  · exact fun ω => schedule_potential_span (f ω) hp
  · intro ω u hu hpred w
    let s := f ω
    let sol := coveredSolution P prior r hr sp
    have hb : SpanAtMost sol.bias (E*Λ) := fun x y => hspan (covered x) (covered y)
    have ho : LabelOscillation sol.bias Λ := by
      intro i x y h
      exact hosc i (covered x) (covered y) (fun j hj => by simp only [covered,h j hj])
    have h := true_slot A (Q ω) assignmentEdges Prod.fst Prod.snd s.price s.left s.right
      s.selector sol m u Λ p₀ ξ (E*Λ) rfl assignment_matching
      (fun a => matching_card (assignment_matching a))
      (fun z => matching_card (s.selector.maximal z).2.1) s.left_nonneg s.right_nonneg s.rules
      hu (inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)) hp
      (fun z e => hpred e (Law.point (z e).1) (age z e)) hb ho s.bias_span s.residual w
    change sp.gain/3-m*u*((1+Λ)/3+1/p₀)-4*ξ/3 ≤
      score (s.selector.model A) (φ ω) w () - φ ω w at h
    linarith only [h]

#print axioms scheduledRedrawRegret

end
end RestlessMatchings.RedrawRegret
