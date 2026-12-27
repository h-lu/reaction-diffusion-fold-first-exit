module

public import Solution.Damped.WeakReturn

@[expose] public section

/-! # A second-order remainder when the vertical Hessian vanishes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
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

def bulk (p : Model) (K ε A C : ℝ) := cost p 0 * K * (ε*C + 3*A) * C

lemma bulk_bound (hl : 0 < p.L) (hf : HessianControl φ δ K)
    (hr : Range p δ L ε u v) (hr' : Range p δ L ε u' v') (he : 0 ≤ ε)
    (hu : l2 p (u'-u) ≤ C) (hv : l2 p (v'-v) ≤ C)
    (hd : 0 < d) (hz : onSegment p u v u' v' (Below φ d)) :
    ‖lower p 2 (nonlinear hl φ ε u v u' v')‖ ≤ bulk p K ε (l2 p (u'-u)) C := by
  have ht := taylor (w:=0) (C:=bulk p K ε (l2 p (u'-u)) C) hl hf.smooth hr hr'
  simp only [smul_zero,sub_zero] at ht
  apply ht
  intro s hs
  have hm := mix_range hr hr' hs
  have h₀ := hf.vv.vanish hl hm (fun x hx => hz s hs x hx 0 hd)
  rw [abs_of_nonneg he] at h₀
  have h₁ := (hf.uv.field hl hm).triple hl hf.pos.le (le_refl (l2 p (u'-u))) hv
  have h₂ := (hf.uu.field hl hm).triple hl hf.pos.le (le_refl (l2 p (u'-u))) hu
  unfold quadratic
  refine (lower_three p _ _ _).trans ?_
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (add_le_add (add_le_add (h₀.triple hl (mul_nonneg hf.pos.le he) hv hv)
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))) h₂).trans_eq ?_
  unfold bulk
  ring

lemma bulk_raw (P : Motion h x y ε T) (hf : HessianControl φ h.R K)
    (ht : t ∈ Icc 0 T) (hd : 0 < d)
    (hz : LowerOn p φ d (m.run 0 ε x) (m.run 0 ε y) t)
    (hu : l2 p (Injection.du m x y ε t) ≤ C) (hv : l2 p (Injection.dv m x y ε t) ≤ C) :
    ‖lower p 3 (raw ip.rp.fc.fb.hL φ m x y ε t)‖ ≤
      bulk p K ε (l2 p (Injection.du m x y ε t)) C := by
  have hh := (P.pair ht).data
  simp only [Injection.du,Injection.dv,errU,errV,proj_zero] at hu hv ⊢
  exact (Correction.lower_antitone p (by decide : 2 ≤ 3) _).trans
    (bulk_bound ip.rp.fc.fb.hL hf hh.start hh.finish P.param.1.le hu hv hd hz)

lemma common_bound (h : Setup ip B m E b θ I) :
    ∃ K, HessianControl p.f h.R K ∧ HessianControl p.g h.R K := by
  have hm {φ : Reaction} {a b : ℝ} (H : HessianControl φ h.R a) (hab : a ≤ b) :
      HessianControl φ h.R b :=
    ⟨H.smooth,H.pos.trans_le hab,H.vv.mono hab,H.uv.mono hab,H.uu.mono hab⟩
  obtain ⟨a,hf⟩ := hessian_control h.W.region.fast
  obtain ⟨b,hg⟩ := hessian_control h.W.region.slow
  exact ⟨max a b,hm hf (le_max_left _ _),hm hg (le_max_right _ _)⟩

end FoldExit.Damped
