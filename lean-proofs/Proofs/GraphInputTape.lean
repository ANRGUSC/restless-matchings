import Mathlib.Data.Nat.Size
import Proofs.BPMRuntimeOutput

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

private theorem part {k : ℕ} (f : Fin k → List Bool) (i : Fin k) :
    (f i).length ≤ (graphFieldTape f).length := by
  rw [graphFieldTape,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  exact Finset.single_le_sum (f:=fun j => (f j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem field {x h : ℕ} (bound : (framedNatural x).length ≤ h) : x ≤ 2^h := by
  have own : x.size ≤ (framedNatural x).length := by
    simp [framedNatural,←Nat.size_eq_bits_len] <;> omega
  have small := own.trans bound
  exact (Nat.lt_size_self x).le.trans (Nat.pow_le_pow_right Nat.zero_lt_two small)

private theorem rational {x : ℚ} {h} (bound : (framedRat x).length ≤ h) : (Fraction.ofRat x).Fits h := by
  simp only [framedRat,List.length_cons,List.length_append] at bound
  exact ⟨x.den_pos, field (x:=x.num.natAbs) (by omega),field (x:=x.den) (by omega)⟩

theorem graphInputCovers {u v e} {s d : Fin e → ℕ}
    (left : Fin e → Fin u) (right : Fin e → Fin v)
    (m : ∀ j, LocalLP.Input (Fin (s j+1)) (Fin (d j))) :
    let h := (graphInputTape left right m).length
    u+v ≤ h ∧ e ≤ h ∧ ∀ j, s j ≤ h ∧ d j ≤ h ∧
      (∀ i, (Fraction.ofRat ((m j).reward i)).Fits h) ∧
      (∀ i k, (Fraction.ofRat ((m j).weight i k)).Fits h) ∧
      (∀ i t, (Fraction.ofRat ((m j).switch i t)).Fits h) ∧
      ∀ t, (m j).age t ≤ 2^h := by
  intro h
  let blocks := fun j => framedNatural (left j).val ++ framedNatural (right j).val ++ localInputTape (m j)
  have total : h = (u+1)+(v+1)+(e+1)+(graphFieldTape blocks).length := by
    simp [h,graphInputTape,dimensionTape,blocks] <;> omega
  refine ⟨by omega,by omega,?_⟩
  intro j
  have one := part blocks j
  change (framedNatural (left j).val ++ framedNatural (right j).val ++ localInputTape (m j)).length ≤ (graphFieldTape blocks).length at one
  rw [List.length_append,List.length_append] at one
  have loc : (localInputTape (m j)).length ≤ h := by omega
  simp only [localInputTape,List.length_append,dimensionTape,List.length_replicate,List.length_singleton] at loc
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro i
    apply rational
    have := part (fun k => framedRat ((m j).reward k)) i
    omega
  · intro i k
    apply rational
    have := part (fun z => graphFieldTape (fun l => framedRat ((m j).weight z l))) i
    have := part (fun l => framedRat ((m j).weight i l)) k
    omega
  · intro i t
    apply rational
    have := part (fun z => graphFieldTape (fun l => framedRat ((m j).switch z l))) i
    have := part (fun l => framedRat ((m j).switch i l)) t
    omega
  · intro t
    apply field
    have := part (fun l => framedNatural ((m j).age l)) t
    omega

#print axioms graphInputCovers
end RestlessMatchings.Planning.BPMRuntime
