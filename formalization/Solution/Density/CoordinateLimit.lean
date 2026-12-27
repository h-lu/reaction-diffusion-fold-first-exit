module

public import Solution.Density.ScaledEstimate

@[expose] public section

/-! # The full diagonal limit of the rescaled observation density -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}

open FoldExit.Homogeneous FoldExit.Curvature
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X}

def symbol (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) :=
  -(2 * weightAt ip B m j)

lemma diagonal_bend (ha : admissible p) (R : Linearized W (flat B.b)) (w : X) (j : ℕ) :
    q p j * Curvature.hessian ip (fieldD R w) (derivative B m (flat B.b) (axis j)).2.1 =
      symbol ip B m j * Q w j := by
  rw [derivative_eq (flat_member W) R]
  change q p j * Curvature.hessian ip (fieldD R w) (fieldD R (axis j)) = _
  rcases j.eq_zero_or_pos with rfl|hj
  · have he : axis 0 = flat 1 := by ext i; rw [axis_apply,flat_apply]
    rw [field_zero ha R (axis 0),he,flat_Q,map_zero,map_zero,mul_zero,Q_apply,ite_eq_left rfl,
      mul_zero]
  have hh : ContDiffAt ℝ 4 (graph ip).height (central B m).v := (flat_member W).height_regular
  rw [central_field W] at hh
  have hs : Curvature.hessian ip (fieldD R w) (fieldD R (axis j)) =
      Curvature.hessian ip (fieldD R (axis j)) (fieldD R w) :=
    (hh.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [hs,field_axis ha R hj,map_smul,smul_apply,smul_eq_mul,
    axis_bend ha W hj,field_zero ha,central_final]
  have hq := q_pos p j
  unfold symbol weightAt
  field_simp

lemma field_limit (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b)) (u : X) :
    Tendsto (fun i => (derivative B m (down p (vs i)) u).2.1) l
      (𝓝 (derivative B m (flat B.b) u).2.1) := by
  have hi := (hv.eventually (nearby J one_pos)).mono fun i hi => hi.1
  have ht := ball_response_eventually h hw hi (Stationary.center_mem J)
    ((constant_fast_limit p B).comp hv) (tendsto_const_nhds (x:=u))
  have hf : Continuous (fun y : Exit => y.2.1) := by fun_prop
  simpa only [Function.comp_def,constantFast,centerPair,down_flat h.hh] using (hf.tendsto _).comp ht

lemma coordinate_limit (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b))
    (hd : Tendsto (fun i => r i • (down p (vs i) - flat B.b)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => (r i • gradient p B m (down p (vs i))) j) l
      (𝓝 (symbol ip B m j * Q w j)) := by
  obtain ⟨R⟩ := (flat_member W).linearized
  obtain ⟨H⟩ := Correction.patch_exists J
  have ht := (apply_limit (normal_variation_limit ha R h.hh hv hd)
    (field_limit J hw hv (axis j))).const_mul (q p j)
  rw [diagonal_bend ha R] at ht
  refine ht.congr' ?_
  filter_upwards [hv.eventually (nearby J H.pos)] with i hi
  have hm : Member W (down p (vs i)) := ball_member (x:=constantFast p B (vs i)) h.hh hw hi.1
  have hr : represents p (clock B m (down p (vs i))) (gradient p B m (down p (vs i))) :=
    gradient_spec (x:=constantFast p B (vs i)) H hw hi.1 hi.2
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hr.coordinate,smul_apply,
    smul_eq_mul,← clock_formula hm,mul_left_comm]
  rfl

end FoldExit.Density
