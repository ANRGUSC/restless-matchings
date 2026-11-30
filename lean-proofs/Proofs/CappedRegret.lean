import Statements.CappedRegret
import Proofs.FinitePlanner
import Proofs.MainRegret
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

namespace RestlessMatchings.CappedRegret
open MainRegret Prediction Estimation
noncomputable section

/-- Split the true Bellman value at the exploration boundary. Its remaining
horizon can start at any after-cover label, at the cost of one span endpoint. -/
private theorem split_value {Z A : Type} (p : Horizon.Process Z A) (v : Horizon.Optimum p)
    (H B : ℝ) (L τ : ℕ) (hr : ∀ z a, p.reward z a ≤ H)
    (hs : ∀ z w, |v.value L z-v.value L w| ≤ B) (w z : Z) :
    v.value (τ+L) z ≤ H*τ + v.value L w + B := by
  induction τ generalizing z with
  | zero =>
    simpa using (show v.value L z ≤ v.value L w+B by linarith [(abs_le.mp (hs z w)).2])
  | succ τ ih =>
    rw [show τ+1+L = (τ+L)+1 by omega, v.equality]
    have hx := (p.next z (v.select (τ+L) z)).mono (v.value (τ+L))
      (fun _ => H*τ + v.value L w+B) ih
    rw [Law.constant] at hx
    dsimp only [Horizon.backup]
    push_cast
    linarith [hr z (v.select (τ+L) z)]

private theorem rollout_nonneg {Z A : Type} (p : Horizon.Process Z A)
    (π : ℕ → Z → A) (hr : ∀ z a, 0 ≤ p.reward z a) (n : ℕ) (z : Z) :
    0 ≤ Horizon.rollout p π n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hx := (p.next z (π n z)).mono (fun _ => 0) _ ih
    rw [Law.constant] at hx
    exact add_nonneg (hr z (π n z)) hx

theorem finitePlannerRegret : FinitePlannerRegret := by
  classical
  intro m n _ _ hmn S _ _ _ D T q c hD P prior r fit p₀ ρ δ hp hρ hρ' hδ hδ' hrow
    htrue hdiam hr hproj htime hcap
  dsimp only
  intro hq v vq
  letI : Nonempty (Assignment m n) := ⟨Fin.castLEEmb hmn⟩
  let Λ := (1-ρ)⁻¹
  let B := (Fintype.card (Edge m n) : ℝ)*Λ
  let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
  let β := 12*Real.sqrt (((D : ℝ)+X)/(p₀*q))
  let edges := (design prior r).selected
  let model := FinitePlanner.model P prior r hr id
  let p := Span.process model edges
  let law := explorationLaw hmn q P prior
  let good := fun ω => RowsWithin (rowProb (fit ω)) (rowProb P) β
  let τ := n*(q+1)
  let L := T-τ
  let z₀ : (e : Edge m n) → Label (S e) := fun _ => .unseen 0
  let earn := fun ω => explorationReward r q ω + Horizon.rollout p (vq ω).select L (afterCover hmn q ω)
  let K := 2*(m : ℝ)*(Λ+Λ^2)*β
  let cap := 2*(m : ℝ)*(1+Λ)
  let cost := (m : ℝ)*τ + K*T + B + cap
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd (a : Assignment m n) : (edges a).length = m := by simp [edges,design]
  have hnodup (a : Assignment m n) : (edges a).Nodup :=
    (List.nodup_finRange m).map (fun _ _ h => congrArg Prod.fst h)
  have hΛ : 0 ≤ Λ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hΛ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcost : 0 ≤ cost := by dsimp only [cost,cap]; positivity
  have hDpos : 1 ≤ (D : ℝ) := by
    let e : Edge m n := Classical.choice inferInstance
    exact_mod_cast (show 1 ≤ D from (Fintype.card_pos (α := S e)).trans_le (hD e))
  have hE : 1 ≤ (Fintype.card (Edge m n) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Edge m n) from Fintype.card_pos)
  have hX : 0 < X := by
    apply Real.log_pos
    apply (lt_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hE (zero_le_one.trans hDpos)]
  have hqpos : 0 < q := Nat.cast_pos.mp
    ((mul_pos (mul_pos (by norm_num : (0:ℝ)<32) (inv_pos.mpr hp)) hX).trans_le hq)
  have hT : 1 < T := by
    have h := (Nat.le_mul_of_pos_left (q+1) hn0).trans htime
    omega
  have hTr : 1 < (T:ℝ) := by exact_mod_cast hT
  have hTpos := zero_lt_one.trans hTr
  have hc : 0 < c := by
    by_contra! hz
    have hc0 : c = 0 := by omega
    rw [hc0,pow_zero] at hcap
    have := (le_div_iff₀ hTpos).mp hcap
    linarith
  have hcap' : (T:ℝ)*ρ^c ≤ 1 := by linarith [(le_div_iff₀ hTpos).mp hcap]
  have hL : L ≤ T := Nat.sub_le _ _
  have split : τ+L=T := Nat.add_sub_of_le htime
  have confidence : 1-δ ≤ probability law good :=
    uniform_transition_estimation (Edge m n) (Data S q) S D q hD P p₀ δ hp hrow hδ hδ'
      hq law (startLaw hmn q P prior) (fun e ω => ω e) (exploration_marginal hmn q P prior)
      (fun ω => rowProb (fit ω)) hproj
  have hfail := failure_of_confidence law good δ confidence
  have hrange (z) (a) : 0 ≤ p.reward z a ∧ p.reward z a ≤ m := by
    have hx := total_reward_bounds (fun e => model.law e (z e)) r hr (edges a)
    rw [hd] at hx
    exact hx
  have hs (z w) : |v.value L z - v.value L w| ≤ B := by
    rw [FinitePlanner.value_eq model edges v L]
    exact (Span.finiteValueSpan model edges ρ 1 hρ hρ' zero_le_one le_rfl
      (FinitePlanner.uncappedReset P prior r hr ρ hρ htrue) hnodup L).2 z w
  have hmax : v.value T z₀ ≤ (T:ℝ)*m := by
    simpa using Horizon.biasBridge p v m 0 (fun _ => 0)
      (fun z a => by simpa [Horizon.backup,Law.constant] using (hrange z a).2)
      (fun _ _ => by simp) T z₀
  have hpre (ω) : 0 ≤ explorationReward r q ω :=
    Finset.sum_nonneg (fun e _ => paid_nonneg (r e) (hr e) q (ω e).1 (ω e).2)
  let fail := fun ω => if good ω then (0:ℝ) else 1
  have compare (ω) : v.value T z₀ ≤ earn ω + (cost + (m*T)*fail ω) := by
    by_cases hw : good ω
    · have hrows (e : Edge m n) (a : S e) : TVLe (P e a) (fit ω e a) β := by
        apply (tv_iff_subsets _ _ _).2
        intro F
        simpa only [rowProb,abs_sub_comm] using hw e a F
      have hblock := FinitePlanner.cappedBlockComparison edges m hnodup (fun a => (hd a).le)
        P (fit ω) prior r hr ρ β c T hρ hρ' hβ hc hcap' (hdiam ω) hrows
        v (vq ω) L (afterCover hmn q ω) hL
      have hv := split_value p v m B L τ (fun z a => (hrange z a).2) hs (afterCover hmn q ω) z₀
      rw [split] at hv
      have hscale := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL : (L:ℝ) ≤ T) hK
      change v.value L _ - Horizon.rollout p _ L _ ≤ 2*L*m*(Λ+Λ^2)*β+cap at hblock
      simp only [fail,if_pos hw,mul_zero,add_zero]
      dsimp only [earn,cost,K] at *
      linarith only [hblock,hv,hscale,hpre ω]
    · have nn := add_nonneg (hpre ω) (rollout_nonneg p (vq ω).select (fun z a => (hrange z a).1)
          L (afterCover hmn q ω))
      simp only [fail,if_neg hw,mul_one]
      change 0 ≤ earn ω at nn
      linarith only [nn,hcost,hmax]
  have hm := law.mono (fun _ => v.value T z₀) _ compare
  rw [law.constant,law.add earn,law.add (fun _ => cost),law.constant,law.scale] at hm
  change law.mean fail ≤ δ at hfail
  have hscaled := mul_le_mul_of_nonneg_left hfail (by positivity : 0 ≤ (m:ℝ)*T)
  change v.value T z₀-law.mean earn ≤ (m:ℝ)*n*(q+1)+2*m*(Λ+Λ^2)*T*β+2*B+δ*m*T+cap
  dsimp only [cost,K,τ] at hm
  simp only [Nat.cast_mul,Nat.cast_add_one] at hm
  linarith only [hm,hscaled,hB]

#print axioms finitePlannerRegret

private theorem store_next {E : Type} [DecidableEq E] {S : E → Type}
    (c : ℕ) (base : (e : E) → Label (S e)) (rec : (e : E) → S e → Label (S e))
    (A : List E) (obs : Observations S A) :
    (fun e => store c (BiasPerturbation.nextLabel base rec A obs e)) =
    BiasPerturbation.nextLabel (fun e => store c (base e)) (fun e s => store c (rec e s)) A obs := by
  induction A with
  | nil => rfl
  | cons e es ih =>
    rcases obs with ⟨x,xs⟩
    funext i
    by_cases he : i = e
    · subst i; simp only [BiasPerturbation.nextLabel, Function.update_self]
    · simp only [BiasPerturbation.nextLabel, Function.update_of_ne he]
      exact congrFun (ih xs) i

private theorem capped_backup {E A : Type} [DecidableEq E] {S : E → Type}
    (Q : Kernel S) (prior : (e : E) → Law (S e)) (r : (e : E) → S e → ℝ)
    (hr : ∀ e, UnitTest (r e)) (c : ℕ) (edges : A → List E)
    (f : ((e : E) → Stored (S e) c) → ℝ) (z : (e : E) → Label (S e)) (a : A) :
    Horizon.backup (Span.process (FinitePlanner.model Q prior r hr (fun t => min t c)) edges)
      (fun w => f (fun e => store c (w e))) z a =
    Horizon.backup (Span.process (storedModel Q prior r hr c) edges) f (fun e => store c (z e)) a := by
  let m := FinitePlanner.model Q prior r hr (fun t => min t c)
  let sm := storedModel Q prior r hr c
  have hlaw : (fun e => m.law e (z e)) = fun e => sm.law e (store c (z e)) := by
    funext e
    cases z e <;> rfl
  have hage : (fun e => store c (m.age e (z e))) = fun e => sm.age e (store c (z e)) := by
    funext e
    cases z e with
    | unseen y =>
      apply Prod.ext
      · rfl
      apply Fin.ext
      change min (y+1) c = min (min y c + 1) c
      omega
    | seen x y =>
      apply Prod.ext
      · rfl
      apply Fin.ext
      change min (y+1) c = min (min y c + 1) c
      omega
  change reward (fun e => m.law e (z e)) r (edges a) +
    (productLaw (fun e => m.law e (z e)) (edges a)).mean (fun x =>
      f (fun e => store c (BiasPerturbation.nextLabel (fun e => m.age e (z e)) m.record (edges a) x e))) =
    reward (fun e => sm.law e (store c (z e))) r (edges a) +
    (productLaw (fun e => sm.law e (store c (z e))) (edges a)).mean (fun x =>
      f (BiasPerturbation.nextLabel (fun e => sm.age e (store c (z e))) sm.record (edges a) x))
  rw [hlaw]
  simp_rw [store_next,hage]
  rfl

theorem finiteBackwardInduction : FiniteBackwardInduction := by
  classical
  intro E A _ _ _ _ S _ Q prior r hr c edges
  let full := FinitePlanner.model Q prior r hr (fun t => min t c)
  let sm := storedModel Q prior r hr c
  let cap := fun (z : (e : E) → Label (S e)) e => store c (z e)
  let value := fun n z => Span.value sm edges 1 n (cap z)
  let sel := fun n z => finiteAction sm edges n (cap z)
  have eqn (n : ℕ) (z : (e : E) → Label (S e)) (a : A) :
      Horizon.backup (Span.process full edges) (value n) z a =
      Horizon.backup (Span.process sm edges) (Span.value sm edges 1 n) (cap z) a :=
    capped_backup Q prior r hr c edges _ z a
  have hsup (n : ℕ) (z : (e : E) → Label (S e)) :
      value (n+1) z = Finset.univ.sup' Finset.univ_nonempty
        (Horizon.backup (Span.process sm edges) (Span.value sm edges 1 n) (cap z)) := by
    simp only [value,Span.value,Span.step,Horizon.backup,one_mul]
  let v : Horizon.Optimum (Span.process full edges) := {
    value := value
    select := sel
    zero := fun _ => rfl
    upper := fun n z a => by
      rw [eqn,hsup]
      exact Finset.le_sup' _ (Finset.mem_univ a)
    equality := fun n z => by
      rw [eqn,hsup]
      apply le_antisymm
      · apply Finset.sup'_le
        intro a _
        exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
          (Horizon.backup (Span.process sm edges) (Span.value sm edges 1 n) (cap z))
          Finset.univ_nonempty)).2 a (Finset.mem_univ a)
      · exact Finset.le_sup' _ (Finset.mem_univ _)
  }
  exact ⟨inferInstance, v, fun _ _ => ⟨rfl,rfl⟩⟩

theorem finitePlannerCorollary : FinitePlannerCorollary := ⟨finitePlannerRegret,finiteBackwardInduction⟩

#print axioms finitePlannerCorollary
end
end RestlessMatchings.CappedRegret
