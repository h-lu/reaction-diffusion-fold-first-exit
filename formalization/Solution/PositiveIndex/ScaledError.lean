module

public import Solution.PositiveIndex.ScaledHessian

@[expose] public section

/-! # Error bounds for the suppressed and active Hessian components -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PositiveIndex
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}
open FoldExit.Defect
variable {r' : Run}

def lossFactor (d : ℕ) (ε M a : ℝ) := ε*M^d + M⁻¹ + a

lemma loss_nn (d : ℕ) (he : 0 ≤ ε) (hm : 0 ≤ M) (ha : 0 ≤ a) :
    0 ≤ lossFactor d ε M a := by unfold lossFactor; positivity

lemma suppressed (hl : 0 < p.L) (hK : 0 ≤ K) (hA : 0 ≤ A) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hd : b*s ≤ a) (hw : Expansion.small p w (K*b))
    (hu : l2 p u ≤ C) (hv : l2 p v ≤ C) :
    ‖lower p 2 (s • triple p w u v - 0)‖ ≤ price p K a A C := by
  have hc := (norm_nonneg _).trans hu
  rw [sub_zero,map_smul,norm_smul,Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left (hw.triple hl (mul_nonneg hK hb) hu hv) hs).trans ?_
  have h₀ := mul_le_mul_of_nonneg_right hd hc
  have h₁ := h₀.trans (le_add_of_nonneg_right (show 0 ≤ 2*A by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (cost_pos p 0).le hK)) hc)

lemma active (hl : 0 < p.L) (hK : 0 ≤ K) (he : 0 ≤ ε) (hm : 0 ≤ M)
    (hw : Expansion.small p w K) (hw' : Expansion.small p (w'-w) (K*a)) (ha : 0 ≤ a)
    (hu : l2 p u ≤ C) (hv : l2 p v ≤ C) (hu' : l2 p u' ≤ C)
    (h₁ : l2 p (u-u') ≤ A) (h₂ : l2 p (v-v') ≤ A) (d : ℕ) :
    ‖lower p 2 (triple p w' u v - triple p w u' v')‖ ≤
      price p K (lossFactor d ε M a) A C := by
  apply change_triple hl hK (loss_nn d he hm ha) hw _ hu hv hu' h₁ h₂
  intro x hx
  exact (hw' x hx).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg he (pow_nonneg hm _)) (inv_nonneg.mpr hm))) hK)

lemma hessian_estimate (hl : 0 < p.L) (hf : HessianControl φ δ K)
    (hr : Range p δ L ε u v) (hr' : Range p δ L ε u' v')
    (he : 0 ≤ ε) (hm : 1 ≤ M) (hd : d = 1 ∨ d = 2) (hz : onSegment p u v u' v' (Below φ d))
    (hb : Fit p a A C M (u'-u) (v'-v) ξ η) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖lower p 2 (M^d • quadratic p φ ε (Tails.mix u u' s) (Tails.mix v v' s) (u'-u) (v'-v) -
      principalPart p φ d ε u v ξ η)‖ ≤ 4 * price p K (lossFactor d ε M a) A C := by
  have ht := mix_range hr hr' hs
  have hp := one_pos.trans_le hm
  have hA := (norm_nonneg _).trans hb.errU
  have h₁ : ε*M^d ≤ lossFactor d ε M a :=
    (le_add_of_nonneg_right (inv_pos.mpr hp).le).trans (le_add_of_nonneg_right hb.nn)
  have h₂ : M⁻¹ ≤ lossFactor d ε M a := (le_add_of_nonneg_left
    (mul_nonneg he (pow_nonneg hp.le d))).trans (le_add_of_nonneg_right hb.nn)
  have h₀ : 0 < d := by omega
  have hv := hf.vv.vanish hl ht (fun x hx => hz s hs x hx 0 h₀)
  rw [abs_of_nonneg he] at hv
  have hh := suppressed hl hf.pos.le hA (pow_pos hp d).le he h₁ hv hb.sizeV hb.sizeV
  have hshift {ψ : Reaction} (hc : Control ψ δ K) :=
    hc.shift hl hr hr' hb.smallU hb.smallV hb.nn hs
  rcases hd with (rfl|rfl)
  · rw [scaled_one hl hp,principalPart,ite_eq_left rfl]
    have hu := hf.uu.field hl ht
    rw [← mul_one K] at hu
    have ha := active hl hf.pos.le he hp.le (hf.uv.field hl hr) (hshift hf.uv) hb.nn
      hb.sizeU hb.sizeV hb.refU hb.errU hb.errV 1
    simpa only [zero_add,add_zero] using mixed_total _ _ _ _ _ _ p hh ha
      (suppressed hl hf.pos.le hA (inv_pos.mpr hp).le zero_le_one
        ((one_mul _).le.trans h₂) hu hb.sizeU hb.sizeU)
  rw [scaled_two hl,principalPart,ite_eq_right (by decide : (2:ℕ) ≠ 1)]
  have hu := hf.uv.vanish hl ht (fun x hx => hz s hs x hx 1 (by decide))
  rw [abs_of_nonneg he] at hu
  have ha := active hl hf.pos.le he hp.le (hf.uu.field hl hr) (hshift hf.uu) hb.nn
    hb.sizeU hb.sizeU hb.refU hb.errU hb.errU 2
  have h₃ := (mul_le_mul_of_nonneg_left (le_self_pow₀ hm (by decide : 2 ≠ 0)) he).trans h₁
  simpa only [smul_zero,zero_add] using mixed_total _ _ _ _ _ _ p hh
    (suppressed hl hf.pos.le hA hp.le he h₃ hu hb.sizeU hb.sizeV) ha

end FoldExit.PositiveIndex
