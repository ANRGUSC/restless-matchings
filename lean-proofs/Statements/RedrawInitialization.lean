import Statements.RedrawScheduleRegret
import Statements.RedrawRuntimeQueueScan

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation
noncomputable section

/-- The finite queue tracks retained edges that still require a bad-state
observation. Virtual labels of already cleared edges can continue to age. -/
structure InitState {m n : ℕ} {S : Edge m n → Type} (price : Prices S) where
  labels : Labels S
  todo : Finset (Edge m n)
  retained : ∀ e ∈ todo, 0 < price.w e
  cleared : ∀ e, 0 < price.w e → e ∉ todo → 0 ≤ price.drift e (labels e).1

def initState {m n : ℕ} [NeZero n] {S : Edge m n → Type} (hmn : m ≤ n)
    (price : Prices S) (q : ℕ) (ω : Data S q) : InitState price where
  labels e := (finalState (ω e).1 q (ω e).2, (n-1-(coverIndex hmn e).val)*(q+1))
  todo := Finset.univ.filter fun e => 0 < price.w e
  retained _ h := (Finset.mem_filter.mp h).2
  cleared e hw hn := False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hw⟩))

def firstRemaining {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type} {p : Prices S}
    (y : InitState p) : Edge m n :=
  (firstFlag (fun e => decide (e ∈ y.todo)) (queueOrder m n)).getD (0,0)

def newInitLabels {m n : ℕ} {S : Edge m n → Type} (z : Labels S) (e : Edge m n)
    (x : S e) : Labels S := Function.update (aged z) e (x,0)

def stepInit {m n : ℕ} {S : Edge m n → Type} {p : Prices S} (y : InitState p) (e : Edge m n)
    (he : e ∈ y.todo) (x : S e) : InitState p where
  labels := newInitLabels y.labels e x
  todo := if 0 ≤ p.drift e x then y.todo.erase e else y.todo
  retained i hi := y.retained i (by split at hi <;> first | exact Finset.mem_of_mem_erase hi | exact hi)
  cleared i hw hn := by
    by_cases h : i = e
    · subst i
      simp only [newInitLabels,Function.update_self]
      by_contra! hneg
      simp only [if_neg (not_le.mpr hneg)] at hn
      exact hn he
    · have hold : i ∉ y.todo := by
        intro hi
        apply hn
        split
        · exact Finset.mem_erase.mpr ⟨h,hi⟩
        · exact hi
      simpa [newInitLabels,Function.update_of_ne h,aged] using y.cleared i hw hold

theorem first_mem {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type} {p : Prices S}
    (y : InitState p) (hy : 0 < y.todo.card) : firstRemaining y ∈ y.todo := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp hy
  obtain ⟨j,eqn,ok⟩ := firstFlag_hit (fun k => decide (k ∈ y.todo)) (queueOrder m n)
    ⟨e,queueOrder_mem e,by simpa using he⟩
  simpa only [firstRemaining,eqn,Option.getD_some] using of_decide_eq_true ok

def clearedReady {m n : ℕ} {S : Edge m n → Type} {ch : Channels (Edge m n) S}
    {p₀ ξ : ℝ} (f : FittedSchedule ch p₀ ξ) (y : InitState f.price) (hy : y.todo.card = 0) :
    ReadyState f := by
  have empty : f.price.good y.labels = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hw,hd⟩ := (Finset.mem_filter.mp he).2
    exact (not_lt_of_ge (y.cleared e hw (by simp [Finset.card_eq_zero.mp hy]))) hd
  exact ⟨y.labels, by
    simp only [Prices.Valid, empty]
    exact ⟨⟨fun e h => False.elim (Finset.notMem_empty e h),
      fun e h => False.elim (Finset.notMem_empty e h)⟩,fun e h => False.elim (Finset.notMem_empty e h)⟩⟩

/-- The cyclic cover supplies a full matching including the currently
cleared edge. Its other rewards count while their feedback is ignored. -/
def coveringAssignment {m n : ℕ} [NeZero n] (hmn : m ≤ n) (e : Edge m n) : Assignment m n :=
  ⟨fun i => Regret.channel hmn i (coverIndex hmn e),fun i j h => by
    apply Fin.ext
    have same : i.castLE hmn = j.castLE hmn := add_right_cancel h
    exact congrArg (fun k : Fin n => k.val) same⟩

def queueClearing {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type}
    {ch : Channels (Edge m n) S} {p₀ ξ : ℝ} (hmn : m ≤ n) (P : Kernel S)
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (f : FittedSchedule ch p₀ ξ) :
    Clearing (InitState f.price) (ReadyState f) where
  remaining y := y.todo.card
  attempt y hy :=
    let e := firstRemaining y
    let he := first_mem y hy
    (predict (P e) (Law.point (y.labels e).1) (age y.labels e)).map fun x =>
      ⟨stepInit y e he x, decide (0 ≤ f.price.drift e x), by
        change (if 0 ≤ f.price.drift e x then y.todo.erase e else y.todo).card +
          (if decide (0 ≤ f.price.drift e x) then 1 else 0) ≤ y.todo.card
        by_cases h : 0 ≤ f.price.drift e x
        · simp only [if_pos h,decide_eq_true_eq,if_true]
          exact (Finset.card_erase_add_one (show e ∈ y.todo from he)).le
        · simp [h]⟩
  reward y := ((trueChannels P r hr).model assignmentEdges).reward y.labels
    (coveringAssignment hmn (firstRemaining y))
  ready := clearedReady f

/-- The complete finite-horizon regret bound with cyclic exploration, actual
queue clearing, true padded rewards and the finite-price BPM schedule. -/
def InitializedRedrawRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q c : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ ξ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 →
      0 < δ → δ < 1 → 0 ≤ ξ →
      (∀ e x y, TVLe (P e x) (P e y) ρ) →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → ∀ (hr : ∀ e, UnitTest (r e)),
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      32*p₀⁻¹*X ≤ q →
      let Λ := (1-ρ)⁻¹
      let E := (Fintype.card (Edge m n) : ℝ)
      let β := 12*Real.sqrt ((D+X)/(p₀*q))
      ∀ f : (ω : Data S q) → FittedSchedule (fittedChannels (fit ω) r hr c) p₀ ξ,
      (∀ ω e, 0 < (f ω).price.w e → ∀ x, 0 < (f ω).price.factor e x 1) →
      let clear := fun ω => queueClearing hmn P r hr (f ω)
      let start := fun ω => initState hmn (f ω).price q ω
      (∀ ω, initSlots (clear ω) (T-n*(q+1)) (start ω) ≤ E/p₀) ∧
      ∀ v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P)),
        v.value T (fun _ => .unseen 0)/3 -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            totalEarned (clear ω) ((f ω).selector.model (trueChannels P r hr))
              (T-n*(q+1)) (start ω)) ≤
        m*T*((1+Λ)/3+1/p₀)*(Λ*β+ρ^c) + 4*T*ξ/3 +
        (m*n*(q+1)+E*Λ+m*E/p₀)/3 + E*(2+2/p₀) + δ*m*T

/-- The oracle-free tuned theorem, choosing the logarithmic minimum cutoff
and a rounded integer exploration phase. -/
def OptimizedRedrawRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (p₀ ρ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 →
      (∀ e x y, TVLe (P e x) (P e y) ρ) → (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      ∀ (hr : ∀ e, UnitTest (r e)),
      let E := (Fintype.card (Edge m n) : ℝ)
      let δ := (T:ℝ)⁻¹
      let X := Real.log (4*E*D/δ)
      let Λ := (1-ρ)⁻¹
      let C := (1+Λ)/3+1/p₀
      let a := (m:ℝ)*n/3
      let b := 12*m*C*Λ*Real.sqrt ((D+X)/p₀)
      let qmin := ⌈32*p₀⁻¹*X⌉₊
      let q := explorationChoice a b T qmin
      ∃ c : ℕ, 1 ≤ c ∧ (c:ℝ) ≤ 1+Λ*Real.log T ∧
      (∀ d : ℕ, 1 ≤ d → ρ^d ≤ δ → c ≤ d) ∧ ρ^c ≤ δ ∧
      (n*(q+1) ≤ T →
      ∀ (fit : Data S q → Kernel S),
        (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) →
        (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
          RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      ∀ f : (ω : Data S q) → FittedSchedule (fittedChannels (fit ω) r hr c) p₀ δ,
      (∀ ω e, 0 < (f ω).price.w e → ∀ x, 0 < (f ω).price.factor e x 1) →
      ∀ v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P)),
        v.value T (fun _ => .unseen 0)/3 -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            totalEarned (queueClearing hmn P r hr (f ω)) ((f ω).selector.model (trueChannels P r hr))
              (T-n*(q+1)) (initState hmn (f ω).price q ω)) ≤
        2*(a*b^2)^(1/3 : ℝ)*(T:ℝ)^(2/3 : ℝ)+a*(qmin+2)+m*C+4/3+
        (E*Λ+m*E/p₀)/3+E*(2+2/p₀)+m)

def RedrawLearningBounds : Prop := InitializedRedrawRegret ∧ OptimizedRedrawRegret

end
end RestlessMatchings.RedrawRegret
