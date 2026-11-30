import Statements.OracleRegret
import Proofs.AverageSpan
import Proofs.MainRegret

namespace RestlessMatchings.MainRegret
open Prediction Planning Estimation BiasPerturbation
noncomputable section

/-- Construct both finite-horizon and stationary maximizing selectors on the
same matching actions, observations and information labels used by CCM. -/
theorem exactOracles {m n : ℕ} (hmn : m ≤ n) {S : Edge m n → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] (P : Kernel S)
    (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (ρ : ℝ) (hp : 0 ≤ ρ) (hp' : ρ < 1)
    (row : ∀ e x y, TVLe (P e x) (P e y) ρ) :
    let p := informationModel (design prior r) P
    (∃ s : Solution p, LabelOscillation s.bias (1-ρ)⁻¹ ∧
      SpanAtMost s.bias (Fintype.card (Edge m n) * (1-ρ)⁻¹)) ∧
    Nonempty (Horizon.Optimum (CCM.horizonModel p)) := by
  haveI : Nonempty (Assignment m n) := ⟨Fin.castLEEmb hmn⟩
  let d := design prior r
  let p := informationModel d P
  let model := FinitePlanner.model P prior r hr id
  have hn (a : Assignment m n) : (d.selected a).Nodup :=
    (List.nodup_finRange m).map (fun _ _ eq => congrArg Prod.fst eq)
  have eqp : Span.process model d.selected = CCM.horizonModel p := by
    have law (z : Span.Label (fun e => Label (S e))) : (fun e => model.law e (z e)) =
        (fun e => predict (P e) (d.start z e) (d.age z e)) := by
      funext e
      cases hz : z e <;> simp [model,FinitePlanner.model,d,design,hz]
    change Horizon.Process.mk _ _ = Horizon.Process.mk _ _
    congr 1
    · funext z a
      change reward (fun e => model.law e (z e)) r (d.selected a) = _
      rw [law]
      rfl
    · funext z a
      change (productLaw (fun e => model.law e (z e)) (d.selected a)).map _ = _
      have ageEq : (fun i => model.age i (z i)) = d.ageBase z := by
        funext e
        cases hz : z e <;> simp [model,FinitePlanner.model,FinitePlanner.age,d,design,hz]
      rw [law,ageEq]
      rfl
  obtain ⟨g,h,acoe,span,osc,_⟩ := Span.observationIndexedBiasSpan d.selected hn P prior r hr ρ hp hp' row
  have bell (z : Span.Label (fun e => Label (S e))) :
      g+h z = Finset.univ.sup' Finset.univ_nonempty (fun a => score p h z a) := by
    have hb := acoe z
    change g+h z = Span.step model d.selected 1 h z at hb
    simpa only [Span.step,eqp,CCM.horizonModel,one_mul,score] using hb
  have maxAct (z : Span.Label (fun e => Label (S e))) : ∃ a, g+h z = score p h z a := by
    obtain ⟨a,_,hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => score p h z a)
    exact ⟨a,(bell z).trans hmax⟩
  choose π hπ using maxAct
  refine ⟨⟨⟨g,h,π,?_,hπ⟩,osc,fun x y => (abs_le.mp (span x y)).2⟩,?_⟩
  · intro z a
    rw [bell]
    exact Finset.le_sup' _ (Finset.mem_univ a)
  · rw [← eqp]
    exact ⟨Span.canonicalOptimum model d.selected⟩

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
end RestlessMatchings.MainRegret
