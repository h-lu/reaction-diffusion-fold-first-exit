module

public import Solution.Resolvent.ScaledInverse

public section

/-! # Comparison of the lower graph derivative and the reduced drift derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}

lemma tangent_formula (s : Moment h a) (hk : s.active k) (hp : proj k w = w) :
    lowerD ip.rp.fc k (s.slow k) w =
      solveLin ip.rp.fc k (s.slow k) (-proj k (specMul p (coeff (dy p.f) s k) w)) := by
  have hr := s.root hk
  rw [lowerD_eq hr.lower hr.positive hr.safe hp,fastV,
    fderiv_F_v_eq_mulX ip.rp.fc.fb.hL k hr.safe,mul_eq ip.rp.fc.fb.hL]
  rfl

lemma Close.tangent (hu : Close err Y) (q : Aligned H a err) (hp : projected Y) :
    Close err (fun s k => s.radius • lowerD ip.rp.fc k (s.slow k) (Y s k)) := by
  have hf := coefficient_compare q (h.W.region.fast.partial (0,1,0))
  have hm := ((hf.product hu).project q).neg
  refine (hm.solve q ?_).congr ?_
  · intro s k hk
    rw [← projCLM_eq_proj k (-_),map_neg,projCLM_eq_proj,proj_idem]
  intro s k hk
  rw [tangent_formula s hk (hp s hk)]

lemma drift_row (s : Moment h a) (hk : s.active k) (w : X) :
    slowD ip k (s.slow k) w = proj k (Q (row p (coeff (dx p.g) s k)
      (coeff (dy p.g) s k) (lowerD ip.rp.fc k (s.slow k) w) w)) := by
  have hc := h.H.charts k
  rw [h.H.graph] at hc
  exact (s.root hk).source hc h.W.region (moment_range s hk) w

lemma Close.drift (hu : Close err Y) (q : Aligned H a err) (hp : projected Y) :
    Close err (fun s k => s.radius • slowD ip k (s.slow k) (Y s k)) := by
  have hu' := hu.tangent q hp
  have hv := hu.smul (radius_compare q)
  have hx := coefficient_compare q (h.W.region.slow.partial (1,0,0))
  have hy := coefficient_compare q (h.W.region.slow.partial (0,1,0))
  refine (((hx.product hu').add (hy.product hv)).mean_zero.project q).congr ?_
  intro s k hk
  rw [← map_smul,← map_smul,drift_row s hk]
  rfl

lemma velocity_pair (q : Aligned H a err) : Close err Moment.velocity :=
  ⟨moment_velocity q.start,q.velocity⟩

end FoldExit.Resolvent
