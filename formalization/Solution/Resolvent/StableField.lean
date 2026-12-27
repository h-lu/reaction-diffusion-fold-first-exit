module

public import Solution.Resolvent.TransverseFamily

@[expose] public section

/-! # The bounded part of the elliptic inverse as a contraction -/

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

abbrev stable (s : Moment h a) (k : ℕ) (w : X) :=
  solveStableNeg1 ip.rp.fc.fb.hL ip.rp.fc.fb.gp k (s.coord k) (s.slow k)
    (invQCLM p (-w))

lemma stable_equation (s : Moment h a) (hk : s.active k) (hp : proj k w = w) :
    avg (stable s k w) = 0 ∧
      lap p (stable s k w) (-transverse s k (-w + linear s k (stable s k w))) := by
  have hd := domain_iff.mp (point_mem (s.root hk).toRootField)
  have he : proj k (-w) = -w := by rw [← projCLM_eq_proj,map_neg,projCLM_eq_proj,hp]
  exact (solveStableNeg1_invQ ip.rp.fc.fb.hL ip.rp.fc.fb.gp k hd.1 hd.2 he).2

lemma stable_norm (s : Moment h a) (hk : s.active k) (w : X) :
    ‖stable s k w‖ ≤ 2*(1+(9/4)*(μ p 1)⁻¹)*‖w‖ := by
  have hd := domain_iff.mp (point_mem (s.root hk).toRootField)
  have := mu_pos ip.rp.fc.fb.hL one_pos
  exact (solveStableNeg1_bound ip.rp.fc.fb.hL ip.rp.fc.fb.gp k hd.1 hd.2 _).trans
    (mul_le_mul_of_nonneg_left ((norm_invQCLM_le _ _).trans_eq (norm_neg _)) (by positivity))

lemma stable_regular (q : Aligned H a err) (hu : Close err Y)
    (hp : ∀ (s : Moment h a) {k}, s.active k → proj k (Y s k) = Y s k) :
    regular (fun s k => stable s k (Y s k)) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hu.smooth.norm
    have := mu_pos ip.rp.fc.fb.hL one_pos
    refine ⟨2*(1+(9/4)*(μ p 1)⁻¹)*C,by positivity,?_⟩
    intro s k hk
    exact sob_zero.mpr ((stable_norm s hk _).trans
      (mul_le_mul_of_nonneg_left (hb s hk) (by positivity)))
  | succ j ih =>
    have hb := ((hu.neg.smooth j).add (ih.linear q.start)).transverse q.start
    exact ih.lift hb fun s _ hk => (stable_equation s hk (hp s hk)).2

lemma stable_contract (s : Moment h a) (hk : s.active k) (w : X) :
    ‖negLapInv p ip.rp.fc.fb.hL (transverse s k (linear s k w))‖ ≤ 1/2*‖w‖ := by
  have hd := domain_iff.mp (point_mem (s.root hk).toRootField)
  have hh := norm_stableContr_le ip.rp.fc.fb.hL ip.rp.fc.fb.gp k hd.1 hd.2
  exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

abbrev rhs (s : Moment h a) (k : ℕ) (w y : X) := transverse s k (-w+linear s k y)

lemma stable_fixed (s : Moment h a) (hk : s.active k) (hp : proj k w = w) :
    stable s k w = -negLapInv p ip.rp.fc.fb.hL (rhs s k w (stable s k w)) := by
  obtain ⟨hm,hl⟩ := stable_equation s hk hp
  exact (eq_negLapInv_of_lap ip.rp.fc.fb.hL hm hl).trans (map_neg _ _)

end FoldExit.Resolvent
