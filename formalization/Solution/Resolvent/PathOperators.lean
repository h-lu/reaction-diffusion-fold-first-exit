module

public import Solution.Resolvent.ComparedFamilies

@[expose] public section

/-! # Reaction multipliers and tangent projection on the translated paths -/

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

abbrev coeff (φ : Reaction) (s : Moment h a) (k : ℕ) :=
  react p φ 0 (s.fast k) (s.slow k)
abbrev linear (s : Moment h a) (k : ℕ) :=
  fderiv ℝ (fun u => FoldExit.F p k 0 u (s.slow k)) (s.fast k)
abbrev direction (s : Moment h a) (k : ℕ) :=
  deriv (fun y => (buildChart ip.rp.fc k).U y (s.slow k)) (s.coord k)
abbrev transverse (s : Moment h a) (k : ℕ) :=
  transOp p ip.rp.fc.fb.hL ip.rp.fc.fb.gp k (s.coord k) (s.slow k)

lemma coefficient_bound (ha : Slice H a) (hf : regularOn φ h.R) :
    regular (h := h) (a := a) (coeff φ) := by
  intro j
  obtain ⟨A,hA,hr⟩ := moment_fields ha j
  obtain ⟨M,hm,hb⟩ := tame_reaction ip.rp.fc.fb.hL hf j ip.hR_inc_pos.le h.W.region.cover
  have hM := one_pos.trans_le hm
  refine ⟨M*(1+A),by positivity,?_⟩
  intro s k hk
  have hz := moment_range s hk
  exact hb hz.small hz.fast hz.slow (hr s hk).fast (hr s hk).slow

lemma coefficient_compare (q : Aligned H a err) (hf : regularOn φ h.R) :
    Close err (coeff φ) := by
  obtain ⟨A,hA,hr⟩ := moment_fields q.start 0
  obtain ⟨L,hL,hb⟩ := field_lip ip.rp.fc.fb.hL hf ip.hR_inc_pos.le h.W.region.cover 0 hA.le
  obtain ⟨C,hC,he⟩ := q.fields
  refine (coefficient_bound q.start hf).both (mul_pos hL (one_pos.trans_le hC)) ?_
  intro s
  rw [norm_sub_rev,mul_assoc]
  exact (hb (moment_range s s.left) (moment_range s s.right) (hr s s.left) (hr s s.right)
    (he s)).norm

lemma linear_eq (s : Moment h a) (hk : s.active k) (w : X) :
    linear s k w = proj k (specMul p (coeff (dx p.f) s k) w) := by
  rw [linear,fderiv_F_u_eq_mulX ip.rp.fc.fb.hL k (s.root hk).safe,mul_eq ip.rp.fc.fb.hL]
  rfl

lemma bounded.linear (hu : bounded Y j) (ha : Slice H a) :
    bounded (fun s k => Resolvent.linear s k (Y s k)) j := by
  have hs := coefficient_bound ha (h.W.region.fast.partial (1,0,0)) j
  exact ((hs.product hu).project).congr fun s _ hk => (linear_eq s hk _).symm

lemma Close.linear (hu : Close err Y) (q : Aligned H a err) :
    Close err (fun s k => Resolvent.linear s k (Y s k)) := by
  have hs := coefficient_compare q (h.W.region.fast.partial (1,0,0))
  exact ((hs.product hu).project q).congr fun s _ hk => (linear_eq s hk _).symm

lemma transverse_eq (s : Moment h a) (k : ℕ) (w : X) :
    transverse s k w = w-avg w • direction s k := rfl

lemma direction_lap (s : Moment h a) (hk : s.active k) :
    lap p (direction s k) (-(linear s k (direction s k)-s.slope k • direction s k)) := by
  have hr := s.root hk
  have hd := domain_iff.mp (point_mem hr.toRootField)
  rw [neg_sub,Moment.slope,slope_eq hr.toRootField]
  exact lap_deriv_graphU_a ip.rp.fc.fb.hL _ k (buildChart ip.rp.fc k) rfl
    hd.1 hd.2 hr.lower.2.2.1

end FoldExit.Resolvent
