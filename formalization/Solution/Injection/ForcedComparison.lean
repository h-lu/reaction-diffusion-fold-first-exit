module

public import Solution.Packets.ActualSampling

@[expose] public section

/-! # Integration of forced differences with vanishing initial data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}

structure Forced (p : Model) (j : ℕ) (ε T γ L : ℝ) (U V f g : ℝ → X) (P R : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  pos : 0 < ε
  gamma : 0 < γ
  lip : 0 ≤ L
  fast : mild p 0 1 0 (Icc 0 T) 0 f U
  slow : mild p 0 ε 0 (Icc 0 T) 0 (fun t => ε • g t) V
  cont : ContinuousOn f (Icc 0 T)
  pBound : Majorant T P
  rBound : Majorant T R
  fastBound : ∀ t ∈ Icc 0 T, ‖lower p j (f t - (-γ) • U t)‖ ≤
    γ/2*component p j U t + L*component p j V t + P t
  slowBound : ∀ t ∈ Icc 0 T, ‖lower p j (g t)‖ ≤
    L*(component p j U t + component p j V t) + R t

lemma Forced.coupled (H : Forced p j ε T γ L U V f g₁ P R) :
    Coupled T ε γ L 1 1 (component p j U) (component p j V) P (fun _ => 0) R (fun _ => 0) := by
  have h₀ : Majorant T (fun _ => 0) := ⟨continuousOn_const,fun _ _ => le_rfl⟩
  have hu := majorant_norm H.fast.2.1 p j
  have hv := majorant_norm H.slow.2.1 p j
  refine ⟨H.time,H.pos,H.gamma,H.lip,⟨zero_le_one,le_rfl⟩,one_pos,hu,hv,
    H.pBound,h₀,H.rBound,h₀,?_,?_⟩
  · intro t ht
    refine fast_volterra (M:=1) ht H.gamma.le H.fast H.cont
      (((hu.left (half_pos H.gamma).le).plus (hv.left H.lip)).plus H.pBound) h₀ ?_
    intro s hs
    have hs' := sub_nonneg.mpr hs.2
    rw [lower_heat _ _ hs',mul_zero,add_zero]
    exact (norm_heat_le p hs' _).trans (H.fastBound s ⟨hs.1,hs.2.trans ht.2⟩)
  intro t ht
  refine slow_volterra (M:=1) ht H.pos.le H.slow
    ((((hu.left zero_le_one).plus hv).left H.lip).plus H.rBound) h₀ ?_
  intro s hs
  have hs' := mul_nonneg H.pos.le (sub_nonneg.mpr hs.2)
  rw [lower_heat _ _ hs',mul_zero,add_zero,one_mul]
  exact (norm_heat_le p hs' _).trans (H.slowBound s ⟨hs.1,hs.2.trans ht.2⟩)

def transfer (γ L : ℝ) := 3*coupling γ L+2

lemma transfer_pos (hγ : 0 < γ) (hL : 0 ≤ L) : 0 < transfer γ L := by
  unfold transfer; linarith only [coupling_ge hγ hL]

lemma Forced.total (H : Forced p j ε T γ L U V f g₁ P R) (hw : Width γ L D θ) (ht : ε*T ≤ θ) :
    mass ε T (fun s => component p j U s + component p j V s) ≤
      transfer γ L * (mass ε T P + mass ε T R) := by
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht H.lip)
    (show 0 ≤ coupling γ L+1 by linarith only [coupling_ge H.gamma H.lip])
  have hz : mass ε T (fun _ => 0) = 0 := by simp [mass]
  simpa only [transfer,forcingMass,one_mul,hz,zero_div,add_zero] using
    coupled_mass H.coupled (ht.trans hw.one) (hm.trans hw.absorb)

lemma Forced.slow_uniform (H : Forced p j ε T γ L U V f g₁ P R)
    (hw : Width γ L D θ) (ht : ε*T ≤ θ) (hs : s ∈ Icc 0 T) :
    component p j V s ≤ L * (transfer γ L * (mass ε T P + mass ε T R)) + mass ε T R := by
  have hV := H.coupled.slowEq s hs
  simp only [one_mul,mul_zero,kernel,intervalIntegral.integral_zero,add_zero] at hV
  have hb := ((H.coupled.u.plus H.coupled.v).left H.lip).plus H.rBound
  refine hV.trans ((kernel_zero hs hb H.pos.le).trans ?_)
  rw [mass_add _ H.time ((H.coupled.u.plus H.coupled.v).left H.lip) H.rBound,mass_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (H.total hw ht) H.lip) le_rfl

end FoldExit.Injection
