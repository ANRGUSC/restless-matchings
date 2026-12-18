import Proofs.SharpEstimation
import Statements.SharpRegret
import Proofs.OracleRegret

namespace RestlessMatchings.MainRegret.Sharp
open Prediction Planning Estimation BiasPerturbation
noncomputable section

theorem strongRegret : StrongRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ' hrow
    hdiam hr hproj htime
  dsimp only
  intro hq sp sq v hposc hpspan hqosc hqspan
  let Λ := (1-ρ)⁻¹
  let B := (Fintype.card (Edge m n) : ℝ)*Λ
  let β := 4*Real.sqrt (((D : ℝ) + Real.log (2*(Fintype.card (Edge m n) : ℝ)*D/δ))/(p₀*q))
  let d := design prior r
  let p := informationModel d P
  let law := explorationLaw hmn q P prior
  let good := fun ω => RowsWithin (rowProb (fit ω)) (rowProb P) β
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hd (a : Assignment m n) : (d.selected a).length = m := by simp [d,design]
  have confidence : 1-δ ≤ probability law good :=
    Estimation.Sharp.uniform_transition_estimation (Edge m n) (Data S q) S D q hD P p₀ δ hp hrow hδ hδ'
      hq law (startLaw hmn q P prior) (fun e ω => ω e) (exploration_marginal hmn q P prior)
      (fun ω => rowProb (fit ω)) hproj
  have hfail := failure_of_confidence law good δ confidence
  have hrange (z) (a) : 0 ≤ p.reward z a ∧ p.reward z a ≤ m := by
    have hx := total_reward_bounds (fun e => predict (P e) (d.start z e) (d.age z e)) r hr (d.selected a)
    rw [hd] at hx
    exact hx
  have hpert (ω : Data S q) (hw : good ω) (u : ((e : Edge m n) → Label (S e)) → ℝ)
      (hu : LabelOscillation u Λ) : Within p (informationModel d (fit ω)) u (m*(Λ+Λ^2)*β) := by
    have hrows (e : Edge m n) (a : S e) : TVLe (P e a) (fit ω e a) β := by
      apply (tv_iff_subsets _ _ _).2
      intro F
      simpa only [rowProb,abs_sub_comm] using hw e a F
    intro z a
    exact (componentwise_bias_perturbation (Edge m n) S (fun e => Label (S e)) P (fit ω)
      ρ β (fun _ => β) hρ hρ' hβ (fun _ => hβ) (fun _ => le_rfl) (hdiam ω) hrows
      (d.start z) (d.age z) (d.ageBase z) d.record u r hu hr (d.selected a) m (hd a).le).2
  have holo := CCM.finiteRegret p sp v (fun _ => .unseen 0) law good
    (fun ω => informationModel d (fit ω)) sq (afterCover hmn q) (explorationReward r q)
    T n q m Λ β B δ htime (by positivity) hΛ hβ
    (mul_nonneg (Nat.cast_nonneg _) hΛ) hrange
    (gain_le p sp m B hpspan (fun z a => (hrange z a).2) (fun _ => .unseen 0)) hpspan
    (fun ω => Finset.sum_nonneg (fun e _ => paid_nonneg (r e) (hr e) q (ω e).1 (ω e).2))
    hqspan (fun ω hw => ⟨hpert ω hw sp.bias hposc,hpert ω hw (sq ω).bias (hqosc ω)⟩) hfail
  simpa only [Nat.cast_mul,Nat.cast_add_one] using holo

#print axioms strongRegret

theorem optimizedStrongRegret : OptimizedStrongRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T hD hT P prior r p₀ ρ hp hρ hρ' hr hrow
  dsimp only
  let Λ := (1-ρ)⁻¹
  let B := (Fintype.card (Edge m n) : ℝ)*Λ
  let δ := (T : ℝ)⁻¹
  let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
  let Y := Real.log (2*(Fintype.card (Edge m n) : ℝ)*D/δ)
  let a := (m : ℝ)*n
  let b := 8*(m:ℝ)*(Λ+Λ^2)*Real.sqrt (((D:ℝ)+Y)/p₀)
  let qmin := ⌈16*p₀⁻¹*X⌉₊
  let q := explorationChoice a b T qmin
  intro htime fit hdiam hproj sp sq v hposc hpspan hqosc hqspan
  have hT' : 1 < (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < (T : ℝ) := zero_lt_one.trans hT'
  have hδ : 0 < δ := inv_pos.mpr ht
  have hδ' : δ < 1 := (inv_lt_one₀ ht).mpr hT'
  have hΛ : 0 < Λ := inv_pos.mpr (sub_pos.mpr hρ')
  let e : Edge m n := Classical.choice inferInstance
  have hD' : 1 ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D from (Fintype.card_pos (α := S e)).trans_le (hD e))
  have hE : 1 ≤ (Fintype.card (Edge m n) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Edge m n) from Fintype.card_pos)
  have hY : 0 ≤ Y := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hE (zero_le_one.trans hD')]
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ha : 0 < a := mul_pos hmpos hnpos
  have hnum : 0 < (D : ℝ)+Y := by linarith
  have hb : 0 < b := mul_pos (mul_pos (mul_pos (by norm_num) hmpos)
    (add_pos_of_pos_of_nonneg hΛ (sq_nonneg Λ))) (Real.sqrt_pos_of_pos (div_pos hnum hp))
  obtain ⟨hmin,hqpos,hbalanced⟩ := explorationOptimization a b T qmin ha hb (Nat.cast_pos.mp ht)
  have hqmin : 16*p₀⁻¹*X ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hmin)
  have hmain := strongRegret m n hmn S D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ'
    hrow hdiam hr hproj htime hqmin sp sq v hposc hpspan hqosc hqspan
  have hsqrt : Real.sqrt (((D : ℝ)+Y)/(p₀*q)) = Real.sqrt (((D:ℝ)+Y)/p₀)/Real.sqrt q := by
    rw [← Real.sqrt_div (div_nonneg hnum.le hp.le), div_div]
  have hfail : δ*m*T = m := by dsimp [δ]; field_simp
  have hterm : 2*(m : ℝ)*(Λ+Λ^2)*T*(4*Real.sqrt (((D:ℝ)+Y)/(p₀*q))) = b*T/Real.sqrt q := by
    rw [hsqrt]
    dsimp only [b]
    ring
  simp only [Nat.cast_add_one] at hmain
  change _ ≤ (m:ℝ)*n*(q+1)+2*(m:ℝ)*(Λ+Λ^2)*T*(4*Real.sqrt (((D:ℝ)+Y)/(p₀*q)))+
    2*B+δ*m*T at hmain
  rw [hterm,hfail] at hmain
  change _ ≤ 2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+2*B+m
  exact hmain.trans (add_le_add (add_le_add hbalanced (le_refl (2*B))) (le_refl (m:ℝ)))

#print axioms optimizedStrongRegret

theorem strongRegretBounds : StrongRegretBounds := ⟨strongRegret, optimizedStrongRegret⟩

#print axioms strongRegretBounds

theorem oracleStrongRegret : OracleStrongRegret := by
  intro m n _ _ hmn S _ _ _ D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ' trueDiam hrow
    hdiam hr hproj htime
  dsimp only
  intro hq
  obtain ⟨⟨sp,osc,span⟩,⟨v⟩⟩ := exactOracles hmn P prior r hr ρ hρ hρ' trueDiam
  choose sq qosc qspan using fun ω => (exactOracles hmn (fit ω) prior r hr ρ hρ hρ' (hdiam ω)).1
  exact ⟨sq,v,qosc,qspan,strongRegret m n hmn S D T q hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ'
    hrow hdiam hr hproj htime hq sp sq v osc span qosc qspan⟩

theorem optimizedOracleStrongRegret : OptimizedOracleStrongRegret := by
  intro m n _ _ hmn S _ _ _ D T hD hT P prior r p₀ ρ hp hρ hρ' hr trueDiam hrow
  dsimp only
  intro htime fit hdiam hproj
  obtain ⟨⟨sp,osc,span⟩,⟨v⟩⟩ := exactOracles hmn P prior r hr ρ hρ hρ' trueDiam
  choose sq qosc qspan using fun ω => (exactOracles hmn (fit ω) prior r hr ρ hρ hρ' (hdiam ω)).1
  exact ⟨sq,v,qosc,qspan,optimizedStrongRegret m n hmn S D T hD hT P prior r p₀ ρ hp hρ hρ' hr
    hrow htime fit hdiam hproj sp sq v osc span qosc qspan⟩

theorem oracleRegretBounds : OracleRegretBounds :=
  ⟨oracleStrongRegret,optimizedOracleStrongRegret,strongRegretBounds⟩

#print axioms oracleRegretBounds
end
end RestlessMatchings.MainRegret.Sharp
