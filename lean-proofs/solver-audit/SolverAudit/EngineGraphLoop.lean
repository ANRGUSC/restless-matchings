import SolverAudit.GraphEnvelope
import Proofs.PricingEnvelope
import Proofs.BPMRuntimeLoop
import Proofs.BPMRuntimeExtraction
import Proofs.PriceLoopSetup

namespace RestlessMatchings.NativeSolver.Binary
open Polynomial Planning Planning.BPMRuntime CorrectedPricing

noncomputable def engineLane (g : Engine) (precision : Polynomial ℕ) (h e : ℕ) :=
  (e+4)*((engineEnvelope g precision).outputWidth.eval h+1)+2

def graphGrid (n Δ t : ℕ) := 2^Nat.clog 2 (2*(1+2*Δ)^2*n*t)

noncomputable def engineGraphRun {u v e : ℕ} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (precision : Polynomial ℕ) (h Δ t : ℕ)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
    (a : ∀ j, PriceLayout (s j) (d j)) :
    Option (Vector (Word (engineLane g precision h e)) (u+v)) × ℕ :=
  let n := u+v
  let L := 1+2*Δ
  let w := engineLane g precision h e
  let W := (n+3)*(3*w+1)+3
  let b := (engineEnvelope g precision).queryWidth.eval h
  let oracle := edgeAnswerWords (fun j => (a j).answer g calls) (fun j => (a j).work g b)
  let pass := bipartiteSharedPass (Word.ofNat w 0) (Word.ofNat w 1) (Word.ofNat w L)
    (Word.ofNat w (graphGrid n Δ t)) (Word.ofNat W 0) (Word.ofNat W 1) (Word.ofNat W (2^w))
    (Word.ofNat W t) left right mask oracle
  timedPriceLoop pass (1+L*(2*L*n*Δ*t+1).size) (Vector.replicate n (Word.ofNat w 0))

theorem layoutScalar_eq_register {e : ℕ} {s d : Fin e → ℕ} (a : ∀ j, PriceLayout (s j) (d j))
    (g : Engine) (calls : g.Calls) (j : Fin e) (q : ℚ) :
    priceAnswerValue (fun j => (a j).answer g calls) j q =
      (ramFrame g.program g.C g.e (rowCount (s j) (d j)) (colCount (s j)) ((a j).tape (max q 0))).data
        ((a j).cols none).val := by
  let layout := a j
  let z := max q 0
  let frame := ramFrame g.program g.C g.e (rowCount (s j) (d j)) (colCount (s j)) (layout.tape z)
  have agree := (calls.price _ _ layout.model z layout.age layout.reward (le_max_right _ _) layout.rows layout.cols).2.2.2
  change readTable 0 (g.result (rowCount (s j) (d j),colCount (s j),layout.tape z)).1 (layout.cols none) = _
  change g.result (rowCount (s j) (d j),colCount (s j),layout.tape z) =
    (readVectorList frame 0 (colCount (s j)),readVectorList frame (colCount (s j)) (rowCount (s j) (d j))) at agree
  rw [agree,readVectorList_at]
  simp only [Nat.zero_add] <;> rfl

theorem PriceLayout.inputBounds_mono {s d h b : ℕ} (a : PriceLayout s d)
    (bounds : a.inputBounds h) (hb : h ≤ b) : a.inputBounds b := by
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have fits {x : Fraction} (hf : x.Fits h) : x.Fits b :=
    ⟨hf.1,hf.2.1.trans power,hf.2.2.trans power⟩
  obtain ⟨r,w,f,age⟩ := bounds
  exact ⟨fun i => fits (r i),fun i j => fits (w i j),fun i t => fits (f i t),
    fun t => (age t).trans power⟩

/-- A final LP may have to consume two numerators read from the completed
    word loop. Its precision can depend on the already-computed word width
    without changing the precision of any earlier iteration. -/
noncomputable def finalQuerySize (g : Engine) (pr : Polynomial ℕ) : Polynomial ℕ :=
  X+(engineEnvelope g pr).lane+2

theorem finalDyadicWork {s d h w : ℕ} (a : PriceLayout s d) (g : Engine) (pr : Polynomial ℕ)
    (hs : s ≤ h) (hd : d ≤ h) (fields : a.inputBounds h) (lane : w ≤ (engineEnvelope g pr).lane.eval h)
    (x y grid : Word w) (pos : 0 < grid.value) :
    let E := engineEnvelope g pr
    let H := (finalQuerySize g pr).eval h
    let b := E.queryWidth.eval H
    let q := ((x.value+y.value:ℕ) : ℚ)/grid.value
    (Fraction.ofRat q).Fits b ∧ a.fullWork g b q ≤ (E.fullWork.comp (finalQuerySize g pr)).eval h := by
  let E := engineEnvelope g pr
  let H := (finalQuerySize g pr).eval h
  let b := E.queryWidth.eval H
  let q := ((x.value+y.value:ℕ) : ℚ)/grid.value
  have Hval : H = h+E.lane.eval h+2 := by simp [H,E,finalQuerySize]
  have base : H ≤ b := by
    dsimp [b,E,engineEnvelope,pricingEnvelope]
    simp
    omega
  have room : w+1 ≤ b := by change w ≤ E.lane.eval h at lane; omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) room
  let f : Fraction := ⟨((x.value+y.value:ℕ):ℤ),grid.value⟩
  have num : x.value+y.value ≤ 2^(w+1) := by
    have := word_bound x
    have := word_bound y
    rw [pow_succ]
    omega
  have fits : (Fraction.ofRat q).Fits b := by
    apply fraction_canonical_fits (x:=f)
    refine ⟨pos,?_,(word_bound grid).le.trans (Nat.pow_le_pow_right (by decide) (by omega : w ≤ b))⟩
    exact num.trans pow
  have big : h ≤ H := by omega
  have bound := envelopeLayout a g pr H 0 (hs.trans big) (hd.trans big) (Nat.zero_le _)
  exact ⟨fits,by
    simpa only [Polynomial.eval_comp] using
      ((a.physicalFinal g (a.inputBounds_mono fields (big.trans base)) q fits).1.trans bound.2.2)⟩

/-- The physical graph-price loop uses the actual LP engine at every edge.
    Its running-time polynomial depends on the fixed engine and precision
    polynomial, while its argument bounds only source dimensions and fields. -/
theorem engineGraphLoop {u v e : ℕ} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (precision : Polynomial ℕ) (h Δ t U : ℕ)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
    (a : ∀ j, PriceLayout (s j) (d j))
    (hn : u+v ≤ h) (he : e ≤ h) (hΔ : Δ ≤ h) (hs : ∀ j, s j ≤ h) (hd : ∀ j, d j ≤ h)
    (fields : ∀ j, (a j).inputBounds h) (positive : 0 < t) (tbits : t ≤ 2^U) (prec : U ≤ precision.eval h)
    (inc : ∀ i j, (graphIncidence left right i j : ℚ) = if mask i j then 1 else 0)
    (degree : ∀ i, (∑ j, if mask i j then (1:ℚ) else 0) ≤ Δ) :
    let E := engineEnvelope g precision
    let out := engineGraphRun g calls precision h Δ t left right mask a
    let grid := Word.ofNat (engineLane g precision h e) (graphGrid (u+v) Δ t)
    out.1.map (vertexPrices grid) =
        priceRun ((graphIncidence left right).map (Int.cast : ℤ → ℚ))
          (priceAnswerValue (fun j => (a j).answer g calls)) Δ t ∧
      out.2 ≤ E.loopWork.eval h ∧
      ∀ j (q : ℚ), (Fraction.ofRat q).Fits (E.queryWidth.eval h) →
        (a j).fullWork g (E.queryWidth.eval h) q ≤ E.fullWork.eval h := by
  let E := engineEnvelope g precision
  let n := u+v
  let L := 1+2*Δ
  let den := graphGrid n Δ t
  let b := E.queryWidth.eval h
  let B := E.outputWidth.eval h
  let w := engineLane g precision h e
  let W := (n+3)*(3*w+1)+3
  let K := E.queryWork.eval h
  let grid := Word.ofNat w den
  obtain ⟨hbase,hden,hnum,hL,ht,hb,hbw,hlane,_,budget⟩ :=
    pricingEnvelopeBound precision (C g.B*(X+1)^g.E) normalizeWords.bound (rawWordClock g)
      (rawClock g) h n e Δ t U hn he hΔ tbits prec
  change h ≤ b at hbase
  change den ≤ 2^b at hden
  change 2*Δ*den ≤ 2^b at hnum
  change L ≤ 2^B at hL
  change t ≤ 2^w at ht
  change b ≤ B at hb
  change B < w at hbw
  change w ≤ E.lane.eval h at hlane
  have bounds (j) := (a j).inputBounds_mono (fields j) hbase
  have per (j) := envelopeLayout (a j) g precision h w (hs j) (hd j) hlane
  have pow : 2^B < (2:ℕ)^w := Nat.pow_lt_pow_right (by decide) hbw
  have denB := hden.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have grid_val : grid.value = den := fromNat_exact (denB.trans_lt pow)
  have grid_pos : 0 < grid.value := by rw [grid_val]; exact Nat.two_pow_pos _
  have limit : Δ*den ≤ 2^B := by
    have half : Δ*den ≤ 2*Δ*den := by rw [Nat.mul_assoc]; omega
    exact (half.trans hnum).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have num : 2*(Δ*den) ≤ 2^b := by simpa only [Nat.mul_assoc] using hnum
  have word := nativeWordSolver s d a g calls grid grid_pos (grid_val ▸ hden) num bounds hbw
    (fun j => (per j).1) (fun j => (per j).2.1)
  have wide : w < W := by dsimp only [W]; nlinarith only [Nat.zero_le (n*(3*w+1))]
  have wwide := Nat.pow_lt_pow_right (by decide : 1 < 2) wide
  have one : 1 < (2:ℕ)^w := by have := Nat.two_pow_pos B; omega
  have zero : 0 < (2:ℕ)^w := Nat.two_pow_pos _
  have loop := bipartitePriceLoopDegree u v e Δ t U B K tbits (Word.ofNat w 0) (Word.ofNat w 1)
    (Word.ofNat w L) grid (Word.ofNat W 0) (Word.ofNat W 1) (Word.ofNat W (2^w)) (Word.ofNat W t)
    left right mask _ _ inc degree (fromNat_exact zero) (fromNat_exact one)
    (fromNat_exact (hL.trans_lt pow)) grid_val (fromNat_exact (zero.trans wwide))
    (fromNat_exact (one.trans wwide)) (fromNat_exact wwide) (fromNat_exact (ht.trans_lt wwide))
    positive hL denB limit ht word
  refine ⟨loop.1,loop.2.trans budget,?_⟩
  intro j q fits
  exact ((a j).physicalFinal g (bounds j) q fits).1.trans (per j).2.2

#print axioms engineGraphLoop

/-- Copy the little-endian source cells into a fixed-width lane, padding
    missing cells by zero. The cost includes each source inspection and
    destination write. -/
def loadLane : (w : ℕ) → List Bool → Word w × ℕ
  | 0,_ => (.nil,1)
  | w+1,xs =>
    let t := loadLane w xs.tail
    (.cons (xs.headD false) t.1,t.2+4)

theorem loadLane_spec (w : ℕ) (xs : List Bool) :
    loadLane w xs = (Word.ofNat w (RedrawRuntime.Binary.value xs),4*w+1) := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih =>
    cases xs with
    | nil => simp [loadLane,ih,Word.ofNat,RedrawRuntime.Binary.value,Nat.mul_succ]
    | cons b xs =>
      have odd (n : ℕ) : (1+2*n)%2 = 1 := by omega
      have half (n : ℕ) : (1+2*n)/2 = n := by omega
      cases b <;> simp [loadLane,ih,Word.ofNat,RedrawRuntime.Binary.value,odd,half,Nat.mul_succ]

/-- The loop consumes the supplied unary clock one cell at a time. Its
    branch and control costs coincide with those in the priced loop. -/
def timedCellLoop {S : Type} (pass : S → Bool × S × ℕ) : List Bool → S → Option S × ℕ
  | [],s => let (ok,_,c) := pass s; (if ok then some s else none,c+2)
  | _::xs,s => let (ok,t,c) := pass s
                if ok then (some s,c+2) else
                  let (out,rest) := timedCellLoop pass xs t
                  (out,c+rest+2)

theorem timedCellLoop_eq {S : Type} (pass : S → Bool × S × ℕ) (clock : List Bool) (s : S) :
    timedCellLoop pass clock s = timedPriceLoop pass clock.length s := by
  induction clock generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [timedCellLoop,List.length_cons,timedPriceLoop,ih]

private theorem high_value (w : ℕ) :
    RedrawRuntime.Binary.value (List.replicate w false ++ [true])=2^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp [List.replicate_succ,RedrawRuntime.Binary.value,ih,pow_succ,Nat.mul_comm]

def setupLaneCost (n w W : ℕ) := 4*(4*w+1)+4*(4*W+1)+2*w+2+n*(w+1)+2

theorem setupLaneCost_le (n w W h lane residual : ℕ) (hn : n ≤ h) (hw : w ≤ lane) (hW : W ≤ residual) :
    setupLaneCost n w W ≤ 20*(h+1)^2*(residual+lane+1)^2 := by
  have small : setupLaneCost n w W ≤ 20*(n+1)*(W+w+1) := by
    unfold setupLaneCost
    nlinarith only [Nat.zero_le (n*w),Nat.zero_le (n*W)]
  apply small.trans
  have nv : n+1 ≤ (h+1)^2 := by nlinarith only [hn,Nat.zero_le (h*h)]
  have lanes : W+w+1 ≤ (residual+lane+1)^2 := by
    have r : W+w+1 ≤ residual+lane+1 := by omega
    exact r.trans (by nlinarith only [Nat.zero_le ((residual+lane)*(residual+lane))])
  gcongr

noncomputable def engineGraphRunSetup {u v e : ℕ} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (precision : Polynomial ℕ) (h : ℕ)
    (setup : PriceSetup) (tolerance : List Bool) (left : Fin e → Fin u) (right : Fin e → Fin v)
    (mask : Fin (u+v) → Fin e → Bool) (a : ∀ j, PriceLayout (s j) (d j)) :
    Option (Vector (Word (engineLane g precision h e)) (u+v)) × ℕ :=
  let n := u+v
  let w := engineLane g precision h e
  let W := (n+3)*(3*w+1)+3
  let b := (engineEnvelope g precision).queryWidth.eval h
  let z := loadLane w []
  let o := loadLane w [true]
  let L := loadLane w setup.lipschitz
  let grid := loadLane w setup.grid
  let rz := loadLane W []
  let ro := loadLane W [true]
  let H := loadLane W (List.replicate w false ++ [true])
  let tol := loadLane W tolerance
  let oracle := edgeAnswerWords (fun j => (a j).answer g calls) (fun j => (a j).work g b)
  let pass := bipartiteSharedPass z.1 o.1 L.1 grid.1 rz.1 ro.1 H.1 tol.1 left right mask oracle
  let out := timedCellLoop pass setup.fuel (Vector.replicate n z.1)
  let setupCost := z.2+o.2+L.2+grid.2+rz.2+ro.2+H.2+tol.2+2*w+2+n*(w+1)+2
  (out.1,out.2+setupCost)

theorem engineGraphRunSetup_spec {u v e : ℕ} {s d : Fin e → ℕ}
    (g : Engine) (calls : g.Calls) (precision : Polynomial ℕ) (h : ℕ)
    (vertices degree tolerance : List Bool) (hn : vertices.length = u+v) (nonempty : 0 < u+v)
    (positive : 0 < RedrawRuntime.Binary.value tolerance)
    (left : Fin e → Fin u) (right : Fin e → Fin v) (mask : Fin (u+v) → Fin e → Bool)
    (a : ∀ j, PriceLayout (s j) (d j)) :
    let setup := setupPriceLoop vertices degree tolerance
    let physical := engineGraphRunSetup g calls precision h setup tolerance left right mask a
    let run := engineGraphRun g calls precision h degree.length (RedrawRuntime.Binary.value tolerance) left right mask a
    let w := engineLane g precision h e
    let W := (u+v+3)*(3*w+1)+3
    physical = (run.1,run.2+setupLaneCost (u+v) w W) ∧
      (loadLane w setup.grid).1 = Word.ofNat w (graphGrid (u+v) degree.length (RedrawRuntime.Binary.value tolerance)) := by
  have facts := priceLoopSetup vertices degree tolerance
  obtain ⟨grid,lip,fuel,_⟩ := facts (hn ▸ nonempty) positive
  rw [hn] at grid fuel
  change RedrawRuntime.Binary.value _ = graphGrid (u+v) degree.length _ at grid
  have z : RedrawRuntime.Binary.value [] = 0 := rfl
  have o : RedrawRuntime.Binary.value [true] = 1 := rfl
  have charge (w W n : ℕ) : (4*w+1)+(4*w+1)+(4*w+1)+(4*w+1)+
      (4*W+1)+(4*W+1)+(4*W+1)+(4*W+1)+2*w+2+n*(w+1)+2 = setupLaneCost n w W := by
    unfold setupLaneCost
    ring
  dsimp only
  constructor
  · simp only [engineGraphRunSetup,engineGraphRun,loadLane_spec,z,o,grid,lip,high_value,timedCellLoop_eq,fuel,charge]
  · simp only [loadLane_spec,grid]

#print axioms engineGraphRunSetup_spec
end RestlessMatchings.NativeSolver.Binary
