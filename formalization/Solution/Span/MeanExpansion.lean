module

public import Solution.Span.TransverseDifference
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Taylor expansion of the mean rate in both graph coordinates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}

def ax (r q : Run) (δ t : ℝ) := avg (q.u (t+δ))-avg (r.u t)
def slopeAt (ip : IncomingParams p) (r : Run) (t : ℝ) := slope ip (avg (r.u t)) (r.v t)
def normalAt (ip : IncomingParams p) (r : Run) (t : ℝ) :=
  fderiv ℝ (flux ip) (avg (r.u t),r.v t) ∘L (ContinuousLinearMap.inr ℝ ℝ X)

lemma split_flux (c : VelocityBounds ip.rp.fc C)
    (h₁ : (avg u,v) ∈ Inner.domain ip.rp.fc.fb.gp)
    (h₂ : (avg u',v') ∈ Inner.domain ip.rp.fc.fb.gp)
    (hu : ‖u-u'‖ ≤ A) (hv : ‖v-v'‖ ≤ A) :
    |speed p 0 (chart ip) (avg u) v - speed p 0 (chart ip) (avg u') v' -
      slope ip (avg u') v'*(avg u-avg u') -
      fderiv ℝ (flux ip) (avg u',v') (0,v-v')| ≤ C*A^2 := by
  let z := (avg u',v')
  let d := (avg u,v)-z
  have he : z+d = (avg u,v) := add_sub_cancel _ _
  have hf : ∀ x ∈ Inner.domain ip.rp.fc.fb.gp, JetBound 4 (flux ip) x C := c.chart 0
  have hb := JetBound.linear_error (domain_convex _) hf (by decide) h₂
    (d:=d) (by rwa [show (avg u',v')+d = _ from he])
  have hd : d = (avg u-avg u') • ((1:ℝ),(0:X)) + (0,v-v') := by
    ext <;> simp [d,z]
  have ht := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d)
    (base_dist hu hv) 2) (zero_le_one.trans c.one))
  rw [show (avg u',v')+d = _ from he,hd,map_add,map_smul,smul_eq_mul,← slope_eq c h₂,
    mul_comm (avg u-avg u'),Real.norm_eq_abs,← sub_sub] at ht
  exact ht

lemma Slab.slow (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (H₀ : Sustained p r q δ s T A) (ht : t ∈ Icc s T) :
    ∃ d, HasDerivWithinAt (vx r q δ) d (Iic t) t ∧ ‖d‖ ≤ ε*(B₀.L*A) := by
  obtain ⟨u⟩ := (P.second _ ht).motion he
  obtain ⟨v⟩ := (P.first _ ht).motion he
  refine ⟨_,(offset_deriv u.slow).sub v.slow,?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos P.eps]
  exact mul_le_mul_of_nonneg_left (B₀.velocity P H₀ ht u.lapV v.lapV) P.eps.le

def Bounds.remainder (B₀ : Bounds h a) := μ p 1/8*B₀.gain+3*B₀.op.Fbound*B₀.Y*B₀.K

lemma Bounds.remainder_pos (B₀ : Bounds h a) : 0 < B₀.remainder := by
  have := B₀.gain_pos
  have := B₀.op.hF
  have := one_pos.trans_le B₀.one
  have := one_pos.trans_le B₀.surface.one
  have := mu_pos ip.rp.fc.fb.hL one_pos
  unfold remainder
  positivity

lemma Slab.mean (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (H₀ : Sustained p r q δ s T A) (ht : t ∈ Icc s T) :
    ∃ d, HasDerivWithinAt (ax r q δ) d (Iic t) t ∧
      |d - slopeAt ip r t * ax r q δ t - normalAt ip r t (vx r q δ t)| ≤
        B₀.C*A^2 + (μ p 1/8*(Span.decay p s t*‖residualX ip r q δ s‖)+B₀.remainder*(ε*A)) := by
  obtain ⟨u⟩ := (P.second _ ht).motion he
  obtain ⟨v⟩ := (P.first _ ht).motion he
  have h₁ := (P.second _ ht).geometry he
  have h₂ := (P.first _ ht).geometry he
  obtain ⟨hf,hs⟩ := H₀.2 _ ht
  refine ⟨_,(offset_deriv (mean_fast u.fast u.lapU)).sub (mean_fast v.fast v.lapU),?_⟩
  rw [mean_split ip 0,mean_split ip 0,add_sub_add_comm,add_sub_right_comm,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (split_flux B₀.rates h₁.path h₂.path hf hs) ?_)
  have hb := h₁.reaction h₂ B₀.surface B₀.op hf hs
  refine ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans hb).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (P.decay he H₀ ht)
    (div_nonneg (mu_nonneg p 1) (by norm_num : (0:ℝ) ≤ 8))) le_rfl).trans_eq
      (by unfold Bounds.remainder; ring)

end FoldExit.Span
