import Mathlib.Data.Nat.Size
import Statements.Implementation.BPMRuntimeOutput

namespace RestlessMatchings.Planning.BPMRuntime

/-- Unary framing makes each field self-delimiting. Only the length of
the binary numeral, never the represented age or rational value, is
written in unary. Vertices and states are explicitly enumerated. -/
def framedNatural (x : ℕ) : List Bool :=
  List.replicate x.bits.length true ++ false::x.bits

def framedRat (x : ℚ) : List Bool :=
  decide (x.num<0)::(framedNatural x.num.natAbs ++ framedNatural x.den)

def graphFieldTape {k} (f : Fin k → List Bool) :=
  (List.ofFn f).flatten

def dimensionTape (n : ℕ) := List.replicate n true ++ [false]

def localInputTape {s d} (m : LocalLP.Input (Fin (s+1)) (Fin d)) :=
  dimensionTape (s+1) ++ dimensionTape d ++
    graphFieldTape (fun i => framedRat (m.reward i)) ++
    graphFieldTape (fun i => graphFieldTape (fun j => framedRat (m.weight i j))) ++
    graphFieldTape (fun i => graphFieldTape (fun t => framedRat (m.switch i t))) ++
    graphFieldTape (fun t => framedNatural (m.age t))

def graphInputTape {u v e} {s d : Fin e → ℕ}
    (left : Fin e → Fin u) (right : Fin e → Fin v)
    (m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))) :=
  dimensionTape u ++ dimensionTape v ++ dimensionTape e ++ graphFieldTape (fun j =>
    framedNatural (left j).val ++ framedNatural (right j).val ++ localInputTape (m j))

end RestlessMatchings.Planning.BPMRuntime
