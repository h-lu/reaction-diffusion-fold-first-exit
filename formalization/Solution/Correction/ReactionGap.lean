module

public import Solution.Correction.ReducedPulse

@[expose] public section

/-! # Weak continuity estimates for the reduced reaction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

lemma Patch.reaction_gap (H : Patch h) (hf : regularOn φ h.R) :
    ∃ L > (0:ℝ), ∀ {u v u' v' : X} {j : ℕ}, Zone h H.δ u v → Zone h H.δ u' v' →
      j ≤ order p+2 →
      ‖lower p j (react p φ 0 u' v'-react p φ 0 u v)‖ ≤
        L*(‖lower p j (u'-u)‖+‖lower p j (v'-v)‖) := by
  obtain ⟨A,hA,ha⟩ := H.multiplier (hf.partial (1,0,0))
  obtain ⟨C,hC,hc⟩ := H.multiplier (hf.partial (0,1,0))
  refine ⟨max A C,hA.trans_le (le_max_left _ _),?_⟩
  intro u v u' v' j hu hu' hj
  have he := hu.shift_formula hu' hf 0
  rw [flat_zero,sub_zero,zero_smul,sub_zero] at he
  rw [he,mul_add]
  exact row_bound ip.rp.fc.fb.hL hj ((ha hu hu').mono (le_max_left _ _))
    ((hc hu hu').mono (le_max_right _ _)) _ _

abbrev diffSlow (p : Model) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  slowPath p m 0 x t-slowPath p m n x t
abbrev diffFast (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  fastPath ip m 0 x t-fastPath ip m n x t
def distance (p : Model) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  ‖lower p (order p) (diffSlow p m n x t)‖

lemma Patch.continuous_distance (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) :
    ContinuousOn (distance p m n x) (Icc 0 H.d) :=
  ((lower p (order p)).continuous.comp_continuousOn
    ((H.equation 0 hx).2.1.sub (H.equation n hx).2.1)).norm

lemma Patch.fast_estimate (H : Patch h) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
      ‖lower p (order p) (diffFast ip m n x t)‖ ≤ K*(distance p m n x t+scale p n) := by
  obtain ⟨K,hK,hu⟩ := H.static_gap
  refine ⟨K,hK,?_⟩
  intro n x hx hy t ht
  obtain ⟨hp,hl⟩ := H.stationary_data n hx ht
  exact hu (H.reduced_zone n hx hy ht) (H.reduced_zone 0 hx hy ht) hp hl
    (H.stationary_data 0 hx ht).2 (left_mem_Icc.mpr (Nat.le_add_right _ _))

lemma Patch.local_reaction_gap (H : Patch h) (hf : regularOn φ h.R) :
    ∃ L > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
      ‖lower p (order p) (react p φ 0 (fastPath ip m 0 x t) (slowPath p m 0 x t)-
        react p φ 0 (fastPath ip m n x t) (slowPath p m n x t))‖ ≤
          L*(distance p m n x t+scale p n) := by
  obtain ⟨L,hL,hl⟩ := H.reaction_gap hf
  obtain ⟨K,hK,hk⟩ := H.fast_estimate
  refine ⟨L*(K+1),by positivity,?_⟩
  intro n x hx hy t ht
  refine (hl (H.reduced_zone n hx hy ht) (H.reduced_zone 0 hx hy ht)
    (Nat.le_add_right _ 2)).trans ?_
  rw [mul_assoc,add_mul K,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hk n x hx hy t ht)
    (le_add_of_nonneg_right (scale_pos p n).le)) hL.le

end FoldExit.Correction
