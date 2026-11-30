import Statements.RedrawRuntimePriceLoop
import Proofs.RedrawRuntimeDegree
import Proofs.BPMRuntimeLoop
import Proofs.BPMRuntimeExtraction

namespace RestlessMatchings.RedrawRuntime
open CorrectedPricing Planning.BPMRuntime

theorem learnerPriceLoop : LearnerPriceLoop := by
  intro m n T b K hmn ht
  let L := 1+2*n
  let U := Nat.clog 2 (2*T)
  let B := learnerPriceWidth m n T b
  let w := (m*n+4)*(B+1)+2
  let W := (m+n+3)*(3*w+1)+3
  let den := learnerGrid m n T
  dsimp only []
  intro solve scalar hsolve
  have htU : T ≤ 2^U := (show T≤2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have cap := (priceLoopCost (m+n) (m*n) n T U htU).2.1
  have prec := (priceLoopCost (m+n) (m*n) n T U htU).1
  change n*den ≤ 2^(n.size+priceBaseWidth m n T) at cap
  have hB : B < w := by
    dsimp only [w]; rw [Nat.add_mul]; omega
  have hW : w < W := by
    dsimp only [W]; rw [Nat.add_mul]; omega
  have pL : L ≤ 2^B := (Nat.lt_size_self L).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp only [B,L,learnerPriceWidth]; omega))
  have pd : den ≤ 2^B := Nat.pow_le_pow_right (by decide) (prec.trans
    (by dsimp only [B,learnerPriceWidth,priceBaseWidth,U] at *; omega))
  have pcap : n*den ≤ 2^B := cap.trans (Nat.pow_le_pow_right (by decide)
    (by dsimp only [B,learnerPriceWidth]; omega))
  have tw : T ≤ 2^w := htU.trans (Nat.pow_le_pow_right (by decide)
    (by dsimp only [B,learnerPriceWidth,priceBaseWidth,U] at hB ⊢; omega))
  have fit {x : ℕ} (hx : x ≤ 2^B) : (Word.ofNat w x).value=x :=
    fromNat_exact (hx.trans_lt (Nat.pow_lt_pow_right (by decide) hB))
  have wide {x : ℕ} (hx : x ≤ 2^w) : (Word.ofNat W x).value=x :=
    fromNat_exact (hx.trans_lt (Nat.pow_lt_pow_right (by decide) hW))
  obtain ⟨matrix,flags,degree⟩ := learnerIncidence m n hmn
  have loop := bipartitePriceLoopDegree m n (m*n) n T U B K htU
    (Word.zero w) (Word.ofNat w 1) (Word.ofNat w L) (Word.ofNat w den)
    (Word.zero W) (Word.ofNat W 1) (Word.ofNat W (2^w)) (Word.ofNat W T)
    (leftIndex m n) (rightIndex m n) (observedMask m n) solve scalar flags degree
    (Word.zero_value _) (fit (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))) (fit pL) (fit pd)
    (Word.zero_value _) (wide (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))) (wide le_rfl) (wide tw)
    ht pL pd pcap tw hsolve
  have M : ((Planning.BPMRuntime.graphIncidence (leftIndex m n) (rightIndex m n)).map
      (Int.cast : ℤ → ℚ)) = RedrawRuntime.graphIncidence m n := funext fun i => funext (matrix i)
  rw [M] at loop
  exact loop

#print axioms learnerPriceLoop
end RestlessMatchings.RedrawRuntime
