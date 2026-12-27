module

public import Solution.Kick.TrialForcing

public section

/-! # The normalized fast error as a damped equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}

lemma Trial.contV (D : Trial p ε T w) (P : Motion h x y ε T) (σ : ℝ) :
    ContinuousOn (D.errV m x y σ) (Icc 0 T) :=
  by
    unfold errV
    exact (((directions P).2.1).const_smul σ⁻¹).sub D.contη

lemma Trial.driven (D : Trial p ε T w) (hp : quadraticModel p)
    (P : Perturbation h x y ε T false H n j α) (hm : uniformMatrix h x k L)
    (hk : 2 ≤ k) (hs : 0 < σ) :
    Driven p k (dissipation p B.b) L T (-D.ξ 0) (D.errU m x y σ) (D.errF m x y σ)
      (fun t => L * Convolution.component p k (D.errV m x y σ) t + D.forcingError m x y σ t) := by
  have hl := zero_le_one.trans hm.1
  have he := Incoming.mild_sub (mild_scalar σ⁻¹ (slow_wave_fast P)) D.fast
  rw [smul_zero,zero_sub] at he
  refine ⟨ip.rp.fc.fb.hL,h.W.slope,hl,P.time,he,
    by unfold errF; exact (P.free.2.2.const_smul σ⁻¹).sub D.contF,
    ((majorant_norm (D.contV P.toMotion σ) p k).left hl).plus (D.majorant P.toMotion hs),?_⟩
  exact fun t ht => ⟨_,(hm.2 P.toMotion t ht).shift,D.boundF hp P.toMotion hm hk hs ht⟩

lemma Trial.contGerr (D : Trial p ε T w) (hp : quadraticModel p) (P : Motion h x y ε T) (σ : ℝ) :
    ContinuousOn (D.errG m x y σ) (Icc 0 T) := by
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x P.base ε P.param).stopped.mild P.live.1
  have hd := ((directions P).1.const_smul σ⁻¹).sub D.fast.2.1
  have h₁ := slow_continuous ip.rp.fc.fb.hL hu.2.1 hv.2.1 hd (D.contV P σ)
  have h₂ := (slow_continuous ip.rp.fc.fb.hL hu.2.1 hv.2.1 D.fast.2.1 D.contη).sub D.contG
  exact (h₁.add (((error_cont P).2.const_smul σ⁻¹).add h₂)).congr
    (fun t ht => D.equationG hp P ht σ)

end FoldExit.Kick
