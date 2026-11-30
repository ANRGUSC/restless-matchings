import SolverAudit.BinarySolver

namespace RestlessMatchings.NativeSolver.Binary
open OAI.Optimization.LinearProgramming.RAM

/-- The finite RAM evaluation used by the paper policy. Its smaller memory
    capacity and its instruction clock need only the matrix dimensions. -/
def ramFrame (p : Program) (C e m d : ℕ) (input : List ℚ) : Frame :=
  let fuel := polyBound C e (m+d)
  let cap := 1+programLiterals p+programAddressBound p+m+d+fuel
  (Frame.step p)^[fuel] (snapshot cap (start [m,d] input))

/-- The binary machine returns the *same* two vectors as the deterministic
    RAM policy, including on instances with multiple optimal solutions. -/
theorem readSameRegisters {p : Program} {C e B E m d k : ℕ} {input : List ℚ}
    {t : Fin (k+1) → State ℚ} (trace : Trace p (start [m,d] input) k t)
    (time : k ≤ polyBound C e (m+d)) (width : ∀ i, scalarBound (polyBound B E (totalBits input)) (t i))
    {tag : ℕ} (halt : (t (Fin.last k)).output = some tag) :
    solve p C e B E (m,d,input) =
      (readVectorList (ramFrame p C e m d input) 0 d, readVectorList (ramFrame p C e m d input) d m) := by
  let fuel := polyBound C e (m+d)
  let cap := 1+programLiterals p+programAddressBound p+m+d+fuel
  let N := (inputCode (m,d,input)).length
  let cap' := (capacityPoly p C e).eval N
  let last := t (Fin.last k)
  have eqb : compute p C e B E (m,d,input) = snapshot cap' last :=
    compute_correct trace time width halt
  have small : m+d ≤ cap := by dsimp [cap]; omega
  have large : m+d ≤ cap' := by
    have hn : m + d ≤ N := (inputWidths m d input).1
    dsimp only [cap']; rw [capacity_eval]; omega
  have stop : (snapshot cap last).tag≠0 := by simp [snapshot,Frame.tag,last,halt]
  have fixed : Frame.step p (snapshot cap last) = snapshot cap last := by simp [Frame.step,stop]
  have past := traceSnapshots trace (n:=cap) (by dsimp [cap]; omega)
    (by change k ≤ fuel at time; dsimp [cap]; omega) (Fin.last k)
  have eqr : ramFrame p C e m d input = snapshot cap last := by
    change (Frame.step p)^[fuel] _ = _
    change k ≤ fuel at time
    rw [show fuel=(fuel-k)+k by omega,Function.iterate_add_apply]
    change (Frame.step p)^[fuel-k] ((Frame.step p)^[(Fin.last k).val] _) = _
    rw [past,Function.iterate_fixed fixed]
  have same {offset len : ℕ} (h : offset + len ≤ m + d) :
      readVectorList (snapshot cap' last) offset len = readVectorList (snapshot cap last) offset len := by
    unfold readVectorList
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [snapData _ (by omega),snapData _ (by omega)]
  unfold solve
  rw [eqb,eqr]
  exact Prod.ext (same (offset := 0) (len := d) (by omega))
    (same (offset := d) (len := m) (by omega))

#print axioms readSameRegisters
end RestlessMatchings.NativeSolver.Binary
