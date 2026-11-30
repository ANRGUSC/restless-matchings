import Statements.RedrawRuntimeEndToEnd
import Proofs.RedrawRuntimePricing
import Proofs.RedrawRuntimeExecution

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM Estimation RedrawFit RedrawRegret Binary

theorem redrawWithExactLP : RedrawWithExactLP := by
  classical
  intro m n _ _ hmn S p₀ ρ hS hp hρ hρ'
  obtain ⟨C,hC,perform⟩ := countToPolicyExecution m n hmn S p₀ ρ hS hp hρ hρ'
  refine ⟨C,hC,?_⟩
  intro s size feasible r hr T hT
  dsimp only
  intro solveFit solvePrice
  let q := (executableCover n T).1
  let c := (executableCutoff ρ.num.natAbs ρ.den T).1
  have ratio : (ρ.num.natAbs:ℚ)/ρ.den=ρ := by
    have eq := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hρ)
    have qeq : (ρ.num.natAbs : ℚ) = (ρ.num:ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) eq
    rw [qeq,Rat.num_div_den]
  have hab : ρ.num.natAbs < ρ.den := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ρ.den_pos)).mp (ratio.trans_lt hρ')
  have hc : 0 < c := (cutoffAndEmpiricalEncoding.1 _ _ _ hab hT).1
  choose p success out l rr coords using fun (u : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) =>
    fittedGraphPricing m n hmn s ρ p₀ u r hr hρ' hp c T hc hT (solvePrice u)
  choose schedule w thresh _ drift _ _ positive greedy using fun u =>
    learnerScheduleAssembly m n hmn s ρ p₀ u r hr c (T:ℝ)⁻¹ hc hρ' hp (out u)
  let routines := routinesFromLP (fun e => Fin (s e+1)) (fun e i => (r e i:ℝ)) hr c T
    (fun e data => solveFit e data (feasible e)) schedule positive greedy
  let fit := fun (hist : Data (fun e => Fin (s e+1)) q) => fitFromCounts routines (observedCounts hist)
  have ⟨reward,cost⟩ := perform (fun e => s e+1) size (fun e i => (r e i:ℝ)) hr T hT routines
  refine ⟨fit,fun h => schedule (fit h),fun _ _ => ⟨rfl,fun _ => rfl⟩,?_,reward,cost⟩
  intro h
  let u := fit h
  exact ⟨p u,success u,out u,l u,rr u,coords u,w u,thresh u,drift u,greedy u⟩

#print axioms redrawWithExactLP
end RestlessMatchings.RedrawRuntime
