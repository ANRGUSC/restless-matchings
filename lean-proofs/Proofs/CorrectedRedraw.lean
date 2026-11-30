import Proofs.CorrectedRedrawRows
import Statements.RedrawRuntimePriority

namespace RestlessMatchings.RedrawRegret
open Filter MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

private theorem prefixPaid_nonneg {S : Type} (r : S → ℝ) (hr : UnitTest r)
    (slots : ℕ) (x : S) (q : ℕ) (xs : Steps S q) : 0 ≤ prefixPaid r slots x q xs := by
  induction q generalizing slots x with
  | zero => simp only [prefixPaid]; split <;> first | exact le_rfl | exact (hr _).1
  | succ q ih =>
    rcases xs with ⟨y,ys⟩
    simp only [prefixPaid]; split
    · exact le_rfl
    · exact add_nonneg (hr _).1 (ih _ _ _)

private theorem totalEarned_nonneg {Y W : Type} (clear : Clearing Y W) (post : Model W Unit)
    (hc : ∀ y, 0 ≤ clear.reward y) (hp : ∀ w, 0 ≤ post.reward w ()) (L : ℕ) (y : Y) :
    0 ≤ totalEarned clear post L y := by
  have block (n : ℕ) (w : W) : 0 ≤ blockReward post (fun _ => ()) n w := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      have h := (post.next w ()).mono (fun _ => 0) _ ih
      rw [Law.constant] at h
      exact add_nonneg (hp w) h
  induction L generalizing y with
  | zero => rfl
  | succ L ih =>
    rw [totalEarned]; split
    · exact block _ _
    · rename_i h
      have hz := (clear.attempt y (Nat.pos_of_ne_zero h)).mono (fun _ => 0) _ (fun u => ih u.next)
      rw [Law.constant] at hz
      exact add_nonneg (hc y) hz

theorem correctedRewardForSchedule : CorrectedRewardForSchedule := by
  classical
  intro m n _ _ hmn D p₀ ρ hDpos hp hρ hρ'
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : (0:ℝ)<p₀ := by exact_mod_cast hp
  have hρr : (0:ℝ)≤ρ := by exact_mod_cast hρ
  have hρr' : (ρ:ℝ)<1 := by exact_mod_cast hρ'
  obtain ⟨K,hK,eventual⟩ := correctedBudget m n D p₀ ρ hm hn hDpos hpos hρr hρr'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual.and
    (eventually_precise_rows m n D p₀ ρ hm hn hDpos hpos hρr hρr'))
  let g₁ := (Real.log 2)^(1/3:ℝ)
  have hg₁ : 0<g₁ := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  let E := (Fintype.card (Edge m n):ℝ)
  have hE : 0≤E := Nat.cast_nonneg _
  let excess := ((m:ℝ)*N+E)/g₁
  have hEx : 0≤excess := by dsimp only [excess]; positivity
  have excess_eq : excess*g₁ = (m:ℝ)*N+E := by dsimp only [excess]; field_simp
  refine ⟨K+excess,by linarith,?_⟩
  intro S _ _ _ hD r hr T hT c htail fitAt best make hfac
  let q := cubicCover n T
  let δ := (T:ℝ)⁻¹
  have ht' : (0:ℝ)<T := Nat.cast_pos.mpr hT
  have hδ : 0<δ := inv_pos.mpr ht'
  let ref := fun (ω : Data S q) e => fitAt e (empiricalMatrix (ω e).1 q (ω e).2)
  let fit := fun (ω : Data S q) e => fitAt e (uniformEmpirical (ω e).1 q (ω e).2)
  let f := fun ω => make (fit ω)
  dsimp only
  intro P θ w reg truth prior v
  have near (ω : Data S q) (b : ℝ) (h : RowsWithin (rawRows q ω) (rowProb P) b) :
      RowsWithin (rawRows q ω) (rowProb (fun e => (ref ω e).law)) b := by
    intro e i F
    let v' := ref ω e
    have ht := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (θ e) (w e) (reg e) b).mpr
      (fun k U => by simpa only [rawRows,rowProb,probability_subset,truth] using h e k U)
    have hv := (max_iff_sets (ω e).1 q (ω e).2 ρ p₀ (v'.persistence:ℝ) _ v'.regular b).mp
      ((best e (empiricalMatrix (ω e).1 q (ω e).2) _ _ (reg e)).trans ht)
    change |empirical i (· ∈ F) (ω e).1 q (ω e).2-probability (v'.law i) (· ∈ F)| ≤ b
    simpa only [probability_subset,Fit.singleton] using hv i F
  have hg : g₁ ≤ correctedGrowth T := by
    have ht1 : (1:ℝ)≤T := by exact_mod_cast hT
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [ht1] : (2:ℝ)≤2*T)
    calc
      g₁ ≤ (Real.log (2*(T:ℝ)))^(1/3:ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hl (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left
        (Real.rpow_nonneg ((Real.log_nonneg (by norm_num : 1≤(2:ℝ))).trans hl) _)
        (Real.one_le_rpow ht1 (by norm_num))
  by_cases large : N ≤ T
  · obtain ⟨⟨ht,time,enough,budget⟩,precise⟩ := hN T large
    have htime : n*(q+1) ≤ T := time
    have hδ' : δ < 1 := (inv_lt_one₀ ht').mpr (by exact_mod_cast ht)
    have hdiam := fun e => regular_true_diameter (P e) (reg e) (truth e)
    have entry' (e i j) : (p₀:ℝ) ≤ probability (P e i) (· = j) := by
      rw [truth]; exact (reg e).2.2.2.2 i j
    have perf := (initializedRedrawRegret m n hmn S D T q c hD P prior r
      (fun ω e => (ref ω e).law) p₀ ρ δ δ hpos hρr hρr' hδ hδ' hδ.le hdiam entry'
      (fun ω e => (ref ω e).diameter) hr near time enough (fun ω => make (ref ω))
      (fun ω => hfac (ref ω))).2 v
    let β := 12*Real.sqrt (((D:ℝ)+redrawLog m n D T)/((p₀:ℝ)*q))
    let good := fun ω : Data S q => RowsWithin (rawRows q ω) (rowProb P) β
    have conf : 1-δ ≤ probability (explorationLaw hmn q P prior) good :=
      uniform_transition_estimation (Edge m n) (Data S q) S D q hD P p₀ δ hpos entry' hδ hδ'
        enough _ (startLaw hmn q P prior) (fun e ω => ω e) (exploration_marginal hmn q P prior)
        (rawRows q) (fun _ b h e i F => by
          simp only [rawRows,sub_self,abs_zero]
          have hb := h e i F
          exact (abs_nonneg _).trans hb)
    have agree (ω : Data S q) (g : good ω) : ref ω = fit ω := by
      funext e
      exact congrArg (fitAt e) (uniform_rows_on_event P p₀ β entry' precise q ω g e).symm
    have pay := compareRowPolicies hmn P prior r hr T q c ref fit make good δ htime conf agree
    have refBound : v.value T (fun _ => .unseen 0)/3 -
        correctedReward hmn P prior r hr T q c ref (fun ω => make (ref ω)) ≤ K*correctedGrowth T := by
      simpa only [correctedReward,if_pos htime] using perf.trans (budget c htail)
    have cancel : E*T*δ=E := by dsimp only [δ]; field_simp
    change _ ≤ correctedReward hmn P prior r hr T q c fit f + E*T*δ at pay
    rw [cancel] at pay
    have covercost := mul_le_mul_of_nonneg_left hg hEx
    change v.value T _/3 - correctedReward hmn P prior r hr T q c fit f ≤ _
    nlinarith only [pay,refBound,covercost,excess_eq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) N)]
  · let d := design prior r
    let p := informationModel d P
    have hrange (z) (a : Assignment m n) : p.reward z a ≤ m := by
      have h := total_reward_bounds (fun e => predict (P e) (d.start z e) (d.age z e)) r hr (d.selected a)
      exact h.2.trans_eq (by simp [d,design])
    have vmax : v.value T (fun _ => .unseen 0) ≤ (T:ℝ)*m := by
      simpa using Horizon.biasBridge (CCM.horizonModel p) v m 0 (fun _ => 0)
        (fun z a => by simpa [Horizon.backup,CCM.horizonModel,Law.constant] using hrange z a)
        (fun _ _ => by simp) T (fun _ => .unseen 0)
    have earned : 0 ≤ correctedReward hmn P prior r hr T q c fit f := by
      unfold correctedReward
      rw [← (explorationLaw hmn q P prior).constant 0]
      apply Law.mono
      intro ω
      split
      · apply add_nonneg
        · exact Finset.sum_nonneg (fun e _ => paid_nonneg (r e) (hr e) q (ω e).1 (ω e).2)
        · apply totalEarned_nonneg
          · intro y
            change 0 ≤ ∑ e ∈ assignmentEdges (coveringAssignment hmn (firstRemaining y)),
              ((trueChannels P r hr).predictive y.labels e).mean (r e)
            exact Finset.sum_nonneg (fun e _ => (mean_unit ((trueChannels P r hr).predictive y.labels e) (hr e)).1)
          · intro z
            exact Finset.sum_nonneg (fun e _ => (mean_unit ((trueChannels P r hr).predictive z.val e) (hr e)).1)
      · exact Finset.sum_nonneg (fun e _ => prefixPaid_nonneg _ (hr e) _ _ _ _)
    have hTN : (T:ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge large))
    have hlinear : (T:ℝ)*m ≤ excess*correctedGrowth T := by
      calc
        _ ≤ (m:ℝ)*N := by nlinarith [mul_le_mul_of_nonneg_right hTN (Nat.cast_nonneg (α:=ℝ) m)]
        _ ≤ excess*g₁ := by rw [excess_eq]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hg hEx
    change v.value T _/3 - correctedReward hmn P prior r hr T q c fit f ≤ _
    nlinarith only [vmax,earned,hlinear,mul_nonneg ht'.le (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg hK.le (hg₁.le.trans hg)]

theorem correctedImplementedReward : CorrectedImplementedReward := by
  intro m n _ _ hmn D p₀ ρ hD hp h0 h1
  obtain ⟨C,pos,bound⟩ := correctedRewardForSchedule m n hmn D p₀ ρ hD hp h0 h1
  refine ⟨C,pos,?_⟩
  intro S _ _ _ size r hr T ht c tail routines
  exact bound S size r hr T ht c tail routines.fitAt routines.nearest routines.schedule routines.ageOne

theorem correctedRedrawStatistical : CorrectedRedrawStatistical := by
  classical
  intro m n _ _ hmn D p₀ ρ hDpos hp hρ hρ'
  obtain ⟨C,hC,perform⟩ := correctedImplementedReward m n hmn D p₀ ρ hDpos hp hρ hρ'
  refine ⟨C,hC,?_⟩
  intro S _ _ _ size regular r hr T hT
  let q := cubicCover n T
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨c,hc,tail,least,logBound⟩ := redrawCutoff ρ T (by exact_mod_cast hρ) (by exact_mod_cast hρ') hT
  simp only [one_div] at tail least
  choose θ₀ w₀ h₀ using regular
  choose fitAt nearest using fun e (matrix : S e → S e → ℚ) =>
    rationalFit rationalLPOptima matrix ρ p₀ (θ₀ e) (w₀ e) (h₀ e)
  choose initial ageOne using fun (u : (e : Edge m n) → Fit (S e) ρ p₀) =>
    dyadic_fitted_schedule m n hmn S u r hr c hc hρ' hp (T:ℝ)⁻¹
      (inv_pos.mpr (Nat.cast_pos.mpr hT))
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using hmn
  let make := fun u => { initial u with selector := greedySchedule (initial u).price hcard }
  let routines : LearnerRoutines S ρ p₀ r hr c T := {
    fitAt := fitAt, nearest := nearest, schedule := make, ageOne := ageOne,
    greedy := fun u z => ⟨rfl,rfl,(complete_padding hcard ((make u).selector.choose z)
      ((make u).selector.maximal z).2.1).2.2⟩ }
  exact ⟨(cubicCover_spec n T hn).1,(cubicCover_spec n T hn).2,c,hc,logBound,least,tail,
    routines.fitRows,fun ω => routines.schedule (routines.fitRows ω),
    fun ω e => routines.nearest e (uniformEmpirical (ω e).1 q (ω e).2),
    fun ω => routines.greedy (routines.fitRows ω),perform S size r hr T hT c tail routines⟩

#print axioms correctedRewardForSchedule
#print axioms correctedImplementedReward
#print axioms correctedRedrawStatistical
end
end RestlessMatchings.RedrawRegret
