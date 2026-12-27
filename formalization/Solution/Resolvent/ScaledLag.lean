module

public import Solution.Resolvent.ScaledTangent

@[expose] public section

/-! # Cancelling the pole of the first lag in the aligned coordinates -/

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

abbrev lagInput (s : Moment h a) (k : ℕ) :=
  lowerD ip.rp.fc k (s.slow k) (s.velocity k) - proj k (coeff (de p.f) s k)

lemma lag_formula (s : Moment h a) (hk : s.active k) :
    incomingR ip.rp.fc k (s.slow k) = solveLin ip.rp.fc k (s.slow k) (lagInput s k) := by
  have hr := s.root hk
  have hl : lap p (s.slow k) (s.velocity k-slow p k (buildChart ip.rp.fc k) (s.slow k)) :=
    (s.motion hk).2.1
  have he : reducedDrift ip.rp.fc k (s.slow k) = invQCLM p (s.velocity k) := by
    rw [reducedDrift,← invQCLM_of_lap hl,← map_add,sub_add_cancel]
  rw [incomingR,he,duNeg1_invQ_eq_fderiv_lower ip.rp.fc k hr.lower hr.positive
    (s.motion hk).1,F₁,deriv_F_e ip.rp.fc.fb.hL k hr.safe]
  rfl

lemma lag_projected : projected (fun (s : Moment h a) k => s.radius • lagInput s k) := by
  intro s k hk
  have hr := s.root hk
  dsimp only
  rw [lagInput,lowerD,← projCLM_eq_proj k (_ • _),map_smul,map_sub,projCLM_eq_proj,
    projCLM_eq_proj,proj_idem,proj_lower_deriv ip.rp.fc k hr.lower hr.positive]

lemma lag_pair (q : Aligned H a err) :
    Close err (fun s k => s.margin • incomingR ip.rp.fc k (s.slow k)) := by
  have h₁ := (velocity_pair q).tangent q (fun s _ hk => (s.motion hk).1)
  have h₂ := ((coefficient_compare q (h.W.region.fast.partial (0,0,1))).project q).smul
    (radius_compare q)
  have hv : Close err (fun s k => s.radius • lagInput s k) :=
    (h₁.sub h₂).congr fun s k _ => (smul_sub _ _ _).symm
  refine (hv.solve q lag_projected).congr ?_
  intro s k hk
  rw [lag_formula s hk,solveLin_smul,smul_smul,Moment.radius,
    Real.mul_self_sqrt s.interval.1.le]

lemma product_scale (hL : 0 < p.L) (u v : X) (c : ℝ) :
    specMul p u (c • v) = c • specMul p u v := by
  apply values_ext hL
  intro x hx
  rw [value_specMul hL,value_smul,value_smul,value_specMul hL]
  ring

lemma source_pair (q : Aligned H a err) :
    Close err (fun s k => s.margin • incomingK ip.rp.fc k (s.slow k)) := by
  have hx := coefficient_compare q (h.W.region.slow.partial (1,0,0))
  have he := (coefficient_compare q (h.W.region.slow.partial (0,0,1))).smul
    (same_pair q fun s => s.interval)
  refine (((hx.product (lag_pair q)).add he).mean_zero.project q).congr ?_
  intro s k hk
  rw [(s.root hk).correction h.W.region (moment_range s hk),product_scale ip.rp.fc.fb.hL,
    ← smul_add,← QCLM_eq_Q (_ • _),map_smul,QCLM_eq_Q,← projCLM_eq_proj k (_ • _),
    map_smul,projCLM_eq_proj]

end FoldExit.Resolvent
