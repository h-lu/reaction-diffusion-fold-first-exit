module

public import Solution.Density.MovingNormal

@[expose] public section

/-! # Uniform regularity of the rescaled time gradient -/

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

def tilt (ip : IncomingParams p) (m : Family) (v : X) :=
  normal ip (orbit m v) - avgCLM

lemma absorb_clock (hv : Member W v) (R : Linearized W v)
    (hh : ‖tilt ip m v‖ * ‖(orbit m v).V‖ ≤ 1/2) (w : X) :
    |clock B m v w| ≤ 2 * ‖tilt ip m v‖ * ‖R.final (QCLM w)‖ := by
  have he : clock B m v w = tilt ip m v (fieldD R w) := by
    change (derivative B m v w).1 = _
    rw [clock_formula hv w,derivative_eq hv R]
    rfl
  have h₁ : |clock B m v w| ≤ ‖tilt ip m v‖ * ‖fieldD R w‖ := by
    rw [he]
    exact (tilt ip m v).le_opNorm _
  have h₂ : ‖fieldD R w‖ ≤ ‖R.final (QCLM w)‖ + |clock B m v w| * ‖(orbit m v).V‖ := by
    rw [clock_eq hv R,fieldD,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,← Real.norm_eq_abs,← norm_smul]
    exact norm_add_le _ _
  have ht := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  linarith only [ht,mul_le_mul_of_nonneg_right hh (abs_nonneg (clock B m v w))]

lemma tilt_small (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b)) :
    ∀ᶠ i in l, ‖tilt ip m (down p (vs i))‖ * ‖(orbit m (down p (vs i))).V‖ ≤ 1/2 := by
  obtain ⟨R⟩ := (flat_member W).linearized
  have hz : Tendsto (fun i => (1:ℝ) • (down p (vs i) - flat B.b)) l (𝓝 (0:X)) := by
    simpa only [sub_self,one_smul] using (down_limit h.hh hv).sub_const (flat B.b)
  have hn := normal_variation_limit ha R h.hh hv hz
  simp only [map_zero,one_smul] at hn
  have ht := hn.norm.mul (velocity_at_center J hw hv).norm
  rw [norm_zero,zero_mul] at ht
  exact ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)

lemma scaled_sob (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b))
    (hd : Tendsto (fun i => r i • (down p (vs i) - flat B.b)) l (𝓝 w))
    (hA : 0 ≤ A) (hi : ∀ᶠ i in l, Smoothing.atInput p (k+2) (constantFast p B (vs i)) A) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, Sob p k (r i • gradient p B m (down p (vs i))) C := by
  obtain ⟨R⟩ := (flat_member W).linearized
  have hn := normal_variation_limit ha R h.hh hv hd
  let D := ‖Curvature.hessian ip (fieldD R w)‖ + 1
  have hD : 0 < D := by unfold D; positivity
  have ht := hn.norm.eventually_le_const (lt_add_one _)
  obtain ⟨a,ha',L,hL,hg⟩ := uniform_generator J hw k hA
  obtain ⟨M,hM,hb⟩ := smoothing p (k+2) hL.le ha' (2*W.op.linear)
  refine ⟨D*(2*M),by positivity,?_⟩
  filter_upwards [hv.eventually (nearby J ha'.1),hi,ht,tilt_small ha J hw hv] with i hx hs hh hr
  have hm := ball_member h.hh hw hx.1
  obtain ⟨P⟩ := hm.linearized
  obtain ⟨hT,he⟩ := hg hx.1 hx.2 hs
  let v := down p (vs i)
  have hf : ∀ y, |clock B m v y| ≤ 2 * ‖tilt ip m v‖ * M * ‖lower p (k+2) y‖ := by
    intro y
    refine (absorb_clock hm P hr y).trans ?_
    rw [mul_assoc (2 * _)]
    refine mul_le_mul_of_nonneg_left ((hb hT he P _).trans ?_) (by positivity)
    rw [QCLM_eq_Q,lower_Q]
    exact mul_le_mul_of_nonneg_left (norm_Q_le _) hM.le
  have ho := (gradient_of_bound (by positivity) hf).2
  refine (sob_smul ho (r i)).mono ?_
  change ‖r i • tilt ip m v‖ ≤ D at hh
  rw [norm_smul,Real.norm_eq_abs] at hh
  exact (show |r i| * (2 * ‖tilt ip m v‖ * M) = |r i| * ‖tilt ip m v‖ * (2*M) by ring).trans_le
    (mul_le_mul_of_nonneg_right hh (by positivity))

end FoldExit.Density
