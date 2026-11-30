import SolverAudit.EngineGraphLoop
import Proofs.ExactGraphClock

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime CorrectedPricing BPM
open scoped BigOperators

def exactLayout {s d : ℕ} {K : ThresholdData (Fin (s+1)) (Fin d)} (data : RationalEndpoints K)
    (unit : ∀ i, data.model.reward i ≤ 1) : PriceLayout s d where
  model := data.model
  rows := (finProdFinEquiv.optionCongr.trans (finSuccEquiv ((s+1)*d)).symm).trans
    (finCongr (by simp [rowCount,Fintype.card_prod]))
  cols := (finSuccEquiv (s+1)).symm.trans (finCongr (by simp [colCount]))
  age := data.age ▸ K.age_pos
  reward := unit

def exactMask {u v e} (left : Fin e → Fin u) (right : Fin e → Fin v) (i : Fin (u+v)) (j : Fin e) :=
  decide (graphIncidence left right i j = 1)

noncomputable def exactPreprocessingClock (g : Engine) : Polynomial ℕ :=
  let P : Polynomial ℕ := (X+4)^9
  let E := engineEnvelope g exactPrecisionPolynomial
  100*(P+1)+300*(2*X+(2*P+3)+3)^2+E.loopWork+decodingPolynomial E.lane+
    20*(X+1)^2*(E.residualLane+E.lane+1)^2+laneSizeClock E.outputWidth+10

/-- The source supplies the local endpoint tables. A single encoding-size
bound covers the graph and all fields. This computation pays for writing
its precision, setting up the iteration, solving the graph, and decoding
the actual stopped binary vector. -/
noncomputable def exactBinaryTable {u v e} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (tape : List Bool)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (a : ∀ j, PriceLayout (s j) (d j)) :=
  let h := tape.length
  let n := u+v
  let P := (h+4)^9
  let init := precisionInit tape
  let J := RedrawRuntime.Binary.value init.1
  let setup := setupPriceLoop (List.replicate n false) (List.replicate e false) init.2.1
  let w := engineLane g exactPrecisionPolynomial h e
  let grid := (loadLane w setup.grid).1
  if n=0 then ([],init.2.2+1) else
    let run := engineGraphRunSetup g calls exactPrecisionPolynomial h setup init.2.1 left right (exactMask left right) a
    let decoded := stoppedTable P J grid run.1
    (decoded.1,init.2.2+setup.cost+run.2+decoded.2+laneSizeTicks (engineEnvelope g exactPrecisionPolynomial).outputWidth h e n+1)

private theorem paidStages {i I s S r R d D a A l L : ℕ}
    (hi : i ≤ I) (hs : s ≤ S) (hr : r ≤ R) (hd : d ≤ D) (ha : a ≤ A) (hl : l ≤ L) :
    i+s+(r+a)+d+l+1 ≤ I+S+R+D+A+L+10 := by omega

private theorem emptyStages {i I : ℕ} (hi : i ≤ I) (S R D A L : ℕ) :
    i+1 ≤ I+S+R+D+A+L+10 := by omega

private theorem tableRows {α β : Type} (read : α → β) {src dst : List α × ℕ} {rows : List β}
    (equal : src = dst) (proved : dst.1.map read = rows) : src.1.map read = rows :=
  equal.symm ▸ proved

-- Use the specifications of these programs when composing their runs.
-- Unfolding a graph solver here evaluates its symbolic precision tape.
attribute [local irreducible] engineGraphRunSetup engineGraphRun stoppedTable precisionInit setupPriceLoop loadLane

set_option maxHeartbeats 3200000 in
theorem exactNativePrices {u v e} (s d : Fin e → ℕ)
    (K : ∀ j, ThresholdData (Fin (s j+1)) (Fin (d j)))
    (ch : Channels (Fin e) (fun j => Fin (s j+1))) (rep : Represents K ch)
    (data : ∀ j, RationalEndpoints (K j)) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (g : Engine) (calls : g.Calls) (tape : List Bool)
    (hn : u+v ≤ tape.length) (he : e ≤ tape.length) (dims : ∀ j, s j ≤ tape.length ∧ d j ≤ tape.length)
    (rr : ∀ j i, (Fraction.ofRat ((data j).model.reward i)).Fits tape.length)
    (ww : ∀ j i k, (Fraction.ofRat ((data j).model.weight i k)).Fits tape.length)
    (ff : ∀ j i t, (Fraction.ofRat ((data j).model.switch i t)).Fits tape.length)
    (aa : ∀ j t, (data j).model.age t ≤ 2^tape.length)
    (unit : ∀ j i, (data j).model.reward i ≤ 1) :
    let a := fun j => exactLayout (data j) (unit j)
    let solve := fun j => (a j).answer g calls
    let F := priceAnswerValue solve
    let h := tape.length
    let E := engineEnvelope g exactPrecisionPolynomial
    let result := exactBinaryTable g calls tape left right a
    ∃ p : Fin (u+v) → ℚ,
      result.1.map (Option.map (prefixValue ∘ prefixNumbers)) = List.ofFn (fun i => some (p i)) ∧
      result.2 ≤ (exactPreprocessingClock g).eval h ∧
      graphExactPriceVector (graphIncidence left right) (fun j => (data j).model) solve =
        some (Vector.ofFn fun i => some (p i)) ∧ (∀ i, 0 ≤ p i) ∧
      (∀ j, (Fraction.ofRat (p ((left j).castAdd v)+p ((right j).natAdd u))).Fits (E.queryWidth.eval h)) ∧
      (∀ i, (Fraction.ofRat (p i)).Fits (E.queryWidth.eval h)) ∧
      residualNorm left right (fun j => (F j (p ((left j).castAdd v)+p ((right j).natAdd u)):ℝ))
        (fun x => (p (x.castAdd v):ℝ)) (fun x => (p (x.natAdd u):ℝ)) = 0 := by
  intro a solve F h E result
  let n := u+v
  let M := graphIncidence left right
  let P := (h+4)^9
  let init := precisionInit tape
  let J := RedrawRuntime.Binary.value init.1
  let t := RedrawRuntime.Binary.value init.2.1
  let U := 2*P+2
  let w := engineLane g exactPrecisionPolynomial h e
  let grid := Word.ofNat w (graphGrid n e t)
  let run := engineGraphRun g calls exactPrecisionPolynomial h e t left right (exactMask left right) a
  obtain ⟨jv,tv,_,initCost⟩ := graphPrecisionInit tape
  change J=2^P at jv
  change t=4*J^2 at tv
  change init.2.2 ≤ 100*(P+1) at initCost
  have tpower : t=2^U := by rw [tv,jv,show U=P*2+2 by dsimp [U]; omega,pow_add,pow_mul]; ring
  have pc : U=exactPrecisionPolynomial.eval h := by simp [U,P,exactPrecisionPolynomial]
  have et : 0<t := tpower ▸ Nat.two_pow_pos _
  have fields (j) : (a j).inputBounds h := ⟨rr j,ww j,ff j,aa j⟩
  have inc (i j) : (M i j:ℚ) = if exactMask left right i j then 1 else 0 := by
    obtain ⟨lo,hi⟩ := (graph_columns left right).1 i j
    change 0 ≤ M i j at lo
    change M i j ≤ 1 at hi
    change (M i j:ℚ) = if decide (M i j=1) then 1 else 0
    by_cases eq : M i j=1
    · simp [eq]
    · have z : M i j=0 := by omega
      simp [z]
  have deg (i) : (∑ j, if exactMask left right i j then (1:ℚ) else 0) ≤ e := by
    calc _ ≤ ∑ _j : Fin e, (1:ℚ) := Finset.sum_le_sum fun j _ => by split <;> norm_num
         _ = _ := by simp
  obtain ⟨sem,budget,_⟩ := engineGraphLoop g calls exactPrecisionPolynomial h e t U left right
    (exactMask left right) a hn he he (fun j => (dims j).1) (fun j => (dims j).2) fields et
    tpower.le pc.le inc deg
  change run.1.map (vertexPrices grid) = priceRun _ F e t at sem
  change run.2 ≤ E.loopWork.eval h at budget
  obtain ⟨_,gd,_,_,_,qb,bw,lane,resLane,_⟩ :=
    pricingEnvelopeBound exactPrecisionPolynomial (C g.B*(X+1)^g.E) normalizeWords.bound
      (rawWordClock g) (rawClock g) h n e e t U hn he he tpower.le pc.le
  change E.queryWidth.eval h ≤ E.outputWidth.eval h at qb
  change E.outputWidth.eval h < w at bw
  change w ≤ E.lane.eval h at lane
  change graphGrid n e t ≤ 2^(E.queryWidth.eval h) at gd
  have gridEq : grid.value = graphGrid n e t := fromNat_exact
    (gd.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (qb.trans_lt bw)))
  have vu (j c) : F j c ≤ 1 := (answerUnit _ _ (solve j _ (le_max_right c 0))
    (le_max_right _ _) (a j).age (a j).reward).2
  obtain ⟨p,keys,dec,old,pos,fits,individual,res⟩ := physicalExactGraph s d K ch rep data left right solve vu tape grid
    (gridEq ▸ Nat.two_pow_pos _) run.1 hn he dims rr ww ff aa (tv ▸ sem)
  have bound : 2*(h+P)+1 ≤ E.queryWidth.eval h := by
    simp [E,engineEnvelope,pricingEnvelope,exactPrecisionPolynomial,P]
    omega
  let vertices := List.replicate n false
  let edges := List.replicate e false
  let setup := setupPriceLoop vertices edges init.2.1
  let physical := engineGraphRunSetup g calls exactPrecisionPolynomial h setup init.2.1 left right (exactMask left right) a
  let W := (n+3)*(3*w+1)+3
  have initFacts (nz : 0<n) : physical = (run.1,run.2+setupLaneCost n w W) ∧
      (loadLane w setup.grid).1 = grid := by
    have fac := engineGraphRunSetup_spec g calls exactPrecisionPolynomial h vertices edges init.2.1
      (by simp [vertices,n]) nz et left right (exactMask left right) a
    simpa only [edges,List.length_replicate] using fac
  have clock : (exactPreprocessingClock g).eval h = 100*(P+1)+300*(2*h+(2*P+3)+3)^2+
      E.loopWork.eval h+(decodingPolynomial E.lane).eval h+
      20*(h+1)^2*(E.residualLane.eval h+E.lane.eval h+1)^2+(laneSizeClock E.outputWidth).eval h+10 := by
    simp [exactPreprocessingClock,P,E]
  have indBound : h+P ≤ E.queryWidth.eval h := (show h+P ≤ 2*(h+P)+1 by omega).trans bound
  have referenceRows : (stoppedTable P J grid run.1).1.map (Option.map (prefixValue ∘ prefixNumbers)) =
      List.ofFn (fun i => some (p i)) := by
    simpa only [P,J,init,h] using keys
  have referenceCost : (stoppedTable P J grid run.1).2 ≤ graphDecodeBudget n w P := by
    simpa only [P,J,init,h,n] using dec
  refine ⟨p,?_,?_,old,pos,fun j => (fits j).mono bound,fun i => (individual i).mono indBound,res⟩
  · by_cases zero : n=0
    · have empty : List.ofFn (fun i : Fin (u+v) => some (p i)) = [] :=
        List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using zero)
      dsimp only [result,exactBinaryTable]
      rw [ite_eq_left (show u+v=0 from zero), empty]
      rfl
    · obtain ⟨r,g₁⟩ := initFacts (Nat.pos_of_ne_zero zero)
      dsimp only [result,exactBinaryTable]
      rw [if_neg zero]
      change (stoppedTable P J (loadLane w setup.grid).1 physical.1).1.map _ = _
      have same := congrArg₂ (stoppedTable P J) g₁ (congrArg Prod.fst r)
      exact tableRows (Option.map (prefixValue ∘ prefixNumbers)) same referenceRows
  · refine LE.le.trans ?_ clock.symm.le
    by_cases zero : n=0
    · dsimp only [result,exactBinaryTable]
      rw [if_pos zero]
      exact emptyStages initCost _ _ _ _ _
    · have setupSpec := priceLoopSetup (List.replicate n false) (List.replicate e false) init.2.1
      simp only [List.length_replicate] at setupSpec
      obtain ⟨_,_,_,sc⟩ := setupSpec (Nat.pos_of_ne_zero zero) et
      have len : init.2.1.length = 2*P+3 := (precisionTapeLengths tape).2
      rw [len] at sc
      have sBound : 300*(n+e+(2*P+3)+3)^2 ≤ 300*(2*h+(2*P+3)+3)^2 := by
        have : n+e ≤ 2*h := by change u+v ≤ h at hn; dsimp only [n]; omega
        gcongr
      have dBound := referenceCost.trans (decoderBound E.lane hn lane)
      dsimp only [result,exactBinaryTable]
      rw [if_neg zero]
      change init.2.2+setup.cost+physical.2+(stoppedTable P J (loadLane w setup.grid).1 physical.1).2+laneSizeTicks E.outputWidth h e n+1 ≤ _
      obtain ⟨r,g₁⟩ := initFacts (Nat.pos_of_ne_zero zero)
      have same := congrArg₂ (stoppedTable P J) g₁ (congrArg Prod.fst r)
      have clockEq : physical.2 = run.2+setupLaneCost n w W := congrArg Prod.snd r
      have dCost := (congrArg Prod.snd same).le.trans dBound
      have steps := setupLaneCost_le n w W h (E.lane.eval h) (E.residualLane.eval h) hn lane resLane
      have laneTicks := (laneSizeTicks_spec E.outputWidth h e n he hn).1
      have ss : setup.cost ≤ 300*(2*h+(2*P+3)+3)^2 := sc.trans sBound
      exact (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_left clockEq.le _) _) _) _).trans
        (paidStages initCost ss budget dCost steps laneTicks)

#print axioms exactNativePrices
end RestlessMatchings.NativeSolver.Binary
