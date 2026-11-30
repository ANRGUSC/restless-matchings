import Statements.BPMRuntimeExactPlan

namespace RestlessMatchings.Planning.BPMRuntime
open BPM

/-- The factor-three schedule and its binary designated-slot bound use
the output of the input-derived exact-price iteration and the primal
coordinates of the final certified edge LP calls. -/
def ExactGraphReward : Prop :=
  ∀ (u v e : ℕ) (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j))) (ch : Channels (Fin e) (fun j => Fin (s j+1)))
    (data : ∀ j, RationalEndpoints (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (solve : ∀ j c, 0 ≤ c → PriceAnswer (data j).model c)
    (A : Type) [Nonempty A] (acts : A → Finset (Fin e)), Represents K ch →
    (∀ a, Matching left right (acts a)) →
    let result := graphExactPriceVector (graphIncidence left right) (fun j => (data j).model) solve
    let lp := fun x : Fin u => vertexAt result (x.castAdd v)
    let rp := fun y : Fin v => vertexAt result (y.natAdd u)
    let c := fun j => lp (left j)+rp (right j)
    let solution := fun j => finalEdge data solve j (c j)
    ∃ rows : ∀ j, SolvedEdge (K j),
      (∀ j, (rows j).model = (data j).model ∧ (rows j).c = c j ∧
        (rows j).excess = (solution j).x none ∧ (rows j).potential = (fun i => (solution j).x (some i)) ∧
        (rows j).bits = outputWidth (data j).model (c j) (solution j).x) ∧
      let p := pricesFromLP rows
      ∃ scheduler : Schedule p left right, RewardFactor ch acts p scheduler 3 ∧
        ∀ (z : {z // p.Valid left right z}) (w cap : ℕ) (record : Fin e → SlotRow w)
          (l : Fin u → List Bool) (r : Fin v → List Bool), Function.Injective l → Function.Injective r →
          (∀ j, (record j).edge = (l (left j),r (right j))) →
          (∀ j, (record j).edge.1.length ≤ w ∧ (record j).edge.2.length ≤ w) →
          (∀ j, (record j).retained = decide (0 < p.w j) ∧
            (record j).negative = decide (p.drift j (z.val j).1 < 0) ∧
            (record j).threshold.value = p.threshold j (z.val j).1 ∧
            (record j).age.value = min (age z.val j) cap ∧ p.threshold j (z.val j).1 ≤ cap) →
          let output := slotPlan ((List.finRange e).map record)
          output.1.toFinset = (scheduler.choose z).image (fun j => (record j).edge) ∧
            output.2 ≤ 2+e*(13*w+12+(2*w+3)*(2*e))

end RestlessMatchings.Planning.BPMRuntime
