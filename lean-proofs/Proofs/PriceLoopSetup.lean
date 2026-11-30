import Statements.PriceLoopSetup
import Proofs.RedrawRuntimeCover
import Proofs.GraphPrecisionInit

namespace RestlessMatchings.CorrectedPricing
open RedrawRuntime.Binary
open Planning.BPMRuntime (repeatBlock repeat_spec)

theorem canonicalWord_spec (x : Word) :
    (canonicalWord x).1 = (value x).bits ∧ (canonicalWord x).1.length ≤ x.length ∧
      (canonicalWord x).2 = 1+4*x.length := by
  induction x with
  | nil => simp [canonicalWord,value]
  | cons b bs ih =>
    have nbit : value (b::bs) = Nat.bit b (value bs) := by rw [Nat.bit_val]; simp [value]; omega
    by_cases zero : value bs = 0
    · cases b <;> simp [canonicalWord,nbit,ih.1,ih.2.2,zero,Nat.bit_val] <;> omega
    · have nonempty : (value bs).bits ≠ [] := by
        intro eq
        have := bitval (value bs)
        rw [eq] at this
        exact zero this.symm
      rw [nbit,Nat.bits_append_bit _ _ (by intro h; contradiction)]
      simp [canonicalWord,ih.1,ih.2.2,nonempty]
      have := ih.2.1
      rw [ih.1] at this
      omega

theorem priceLoopSetup : PriceLoopSetup := by
  intro vertices deg t n Δ u L hn hu
  let H := n+Δ+t.length+3
  let x := (encodeIndex n).1
  let d := (encodeIndex Δ).1
  let l := true::d
  let ln := mul l x
  let base := mul t ln.1
  let a := mul l base.1
  let b := mul d base.1
  let hi := canonicalWord a.1
  let lo := canonicalWord b.1
  have en := index_spec n
  have ed := index_spec Δ
  have vl : value l = L := by simp [l,d,ed.1,value,L]
  have m₁ := mul_spec l x
  have m₂ := mul_spec t ln.1
  have m₃ := mul_spec l base.1
  have m₄ := mul_spec d base.1
  have va : value a.1 = L^2*n*u := by
    dsimp only [a,base,ln,x]; rw [m₃.1,m₂.1,m₁.1,vl,en.1]; dsimp only [u]; ring
  have vb : value b.1 = L*n*Δ*u := by
    dsimp only [b,base,ln,d,x]; rw [m₄.1,m₂.1,m₁.1,vl,en.1,ed.1]; dsimp only [u]; ring
  have ca := canonicalWord_spec a.1
  have cb := canonicalWord_spec b.1
  have vlpos : 0<L := by dsimp [L]; omega
  have depthOk := depth_spec (L^2*n*u) (by positivity)
  have ha : hi.1 = (L^2*n*u).bits := ca.1.trans (congrArg Nat.bits va)
  have hb : lo.1 = (L*n*Δ*u).bits := cb.1.trans (congrArg Nat.bits vb)
  have digit : (2*L*n*Δ*u+1).size = lo.1.length+1 := by
    rw [hb,← Nat.size_eq_bits_len (2*L*n*Δ*u+1)]
    have same : 2*L*n*Δ*u+1 = Nat.bit true (L*n*Δ*u) := by rw [Nat.bit_val]; simp; ring
    rw [same,Nat.bits_append_bit _ _ (by simp),List.length_cons]
  let clk := repeatBlock (true::lo.1) (false::(deg++deg))
  have clock := repeat_spec (true::lo.1) (false::(deg++deg))
  change clk = _ at clock
  have lsize : (false::(deg++deg)).length = L := by simp [L,Δ]; omega
  have ok : (depth hi.1).1 = Nat.clog 2 (2*L^2*n*u) := by
    rw [ha,depthOk.1]; congr 1; ring
  have maxX : x.length ≤ H := en.2.1.trans (by dsimp [H]; omega)
  have maxD : d.length ≤ H := ed.2.1.trans (by dsimp [H]; omega)
  have maxL : l.length ≤ H := by change d.length+1 ≤ H; have p := ed.2.1; dsimp only [d,H] at *; omega
  have maxT : t.length ≤ H := by dsimp [H]; omega
  have lim₁ : ln.1.length ≤ 3*H := m₁.2.1.trans (by omega)
  have lim₂ : base.1.length ≤ 5*H := m₂.2.1.trans (by omega)
  have lim₃ : a.1.length ≤ 7*H := m₃.2.1.trans (by omega)
  have lim₄ : b.1.length ≤ 7*H := m₄.2.1.trans (by omega)
  have wd : (L^2*n*u).size ≤ 7*H := by rw [←Nat.size_eq_bits_len,←ha]; exact ca.2.1.trans lim₃
  have wl : lo.1.length ≤ 7*H := cb.2.1.trans lim₄
  have dc : (depth hi.1).2 ≤ 3*(7*H)+4 := by rw [ha]; exact depthOk.2.2.trans (by omega)
  have dk : (depth hi.1).1 ≤ 7*H+1 := by rw [ha]; exact depthOk.2.1.trans (by omega)
  have c₁ := m₁.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul maxL
      (show x.length+2*l.length+3 ≤ 7*H+3 by omega)) 1)
  have c₂ := m₂.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul maxT
      (show ln.1.length+2*t.length+3 ≤ 7*H+3 by omega)) 1)
  have c₃ := m₃.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul maxL
      (show base.1.length+2*l.length+3 ≤ 7*H+3 by omega)) 1)
  have c₄ := m₄.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul maxD
      (show base.1.length+2*d.length+3 ≤ 7*H+3 by omega)) 1)
  change value (powerWord (depth hi.1).1) = _ ∧ value l = _ ∧
    (false::clk.1).length = _ ∧ (encodeIndex n).2+(encodeIndex Δ).2+
    ln.2+base.2+a.2+b.2+hi.2+lo.2+(depth hi.1).2+clk.2+n+2*Δ+(depth hi.1).1+10 ≤ 300*H^2
  rw [(power_spec _).1,ok] <;> try skip
  refine ⟨rfl,vl,?_,?_⟩
  · rw [clock,List.length_cons,List.length_replicate,lsize,digit,List.length_cons]; omega
  · have clockCap : clk.2 ≤ 1+(2*H+1)*(2*(7*H+1)+3) := by
      rw [clock,lsize]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul (by dsimp [L,H]; omega)
      simp only [List.length_cons]; omega
    have ca' : hi.2 ≤ 1+4*(7*H) := ca.2.2.le.trans (by omega)
    have cb' : lo.2 ≤ 1+4*(7*H) := cb.2.2.le.trans (by omega)
    rw [←ok]
    have nh : n ≤ H := by dsimp [H]; omega
    have dh : Δ ≤ H := by dsimp [H]; omega
    have cn := en.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul nh (Nat.add_le_add_right nh 4)) 1)
    have cd := ed.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul dh (Nat.add_le_add_right dh 4)) 1)
    have pos : 3 ≤ H := by dsimp [H]; omega
    have sq := Nat.mul_le_mul_left H pos
    nlinarith only [sq,pos,cn,cd,c₁,c₂,c₃,c₄,ca',cb',dc,dk,clockCap,nh,dh]

#print axioms priceLoopSetup
end RestlessMatchings.CorrectedPricing
