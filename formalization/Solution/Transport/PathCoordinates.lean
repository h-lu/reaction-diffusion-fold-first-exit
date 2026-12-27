module

public import Solution.Transport.MeanLinearization

@[expose] public section

/-! # Slow field, scalar mean, and reconstruction of the full profile -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}

def da (P : Paths h l e σ) (t : ℝ) := avg (P.run.u t) - avg (P.full.u t)
def dv (P : Paths h l e σ) (t : ℝ) := P.run.v t - P.full.v t
def du (P : Paths h l e σ) (t : ℝ) := P.run.u t - P.full.u t
def tangent (P : Paths h l e σ) (t : ℝ) :=
  slope ip (avg (P.full.u t)) (P.full.v t)

lemma field_dist : atDistance p 0 P.run P.full t A ↔ ‖du P t‖ ≤ A ∧ ‖dv P t‖ ≤ A := by
  unfold du dv
  rw [norm_sub_rev,norm_sub_rev (P.run.v t)]
  exact ⟨fun h => ⟨h.fast.norm,h.slow.norm⟩, fun h =>
    ⟨sob_zero.mpr h.1,sob_zero.mpr h.2⟩⟩

lemma du_mean (P : Paths h l e σ) (t : ℝ) : |da P t| ≤ ‖du P t‖ :=
  lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (du P t) 0

lemma continuous_coord (P : Paths h l e σ) :
    ContinuousOn (du P) (Icc (θ/e) P.stop) ∧ ContinuousOn (dv P) (Icc (θ/e) P.stop) ∧
    ContinuousOn (da P) (Icc (θ/e) P.stop) := by
  obtain ⟨h₁,h₂⟩ := P.first.stopped.mild le_rfl
  obtain ⟨h₃,h₄⟩ := P.second.stopped.mild le_rfl
  have hd := (div_pos h.width.pos P.param.1).le
  have f := Icc_subset_Icc hd (min_le_left P.run.t P.full.t)
  have g := Icc_subset_Icc hd (min_le_right P.run.t P.full.t)
  have hu := (h₁.2.1.mono f).sub (h₃.2.1.mono g)
  exact ⟨hu,(h₂.2.1.mono f).sub (h₄.2.1.mono g),avgCLM.continuous.comp_continuousOn hu⟩

lemma Control.reconstruct (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    ‖du P t‖ ≤ c.transverseBound*(σ+e*A) + c.K*(|da P t|+‖dv P t‖) := by
  obtain ⟨q,q'⟩ := c.pair.shadows g ht
  have hd := (c.surface.pair 0 (a := avg (P.run.u t)) (b := avg (P.full.u t))
    (hist_mem.mp (domain_hist q.path)) (hist_mem.mp (domain_hist q'.path))
    (show ‖(avg (P.run.u t), P.run.v t)-(avg (P.full.u t),P.full.v t)‖ ≤ |da P t|+‖dv P t‖ by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))).1
  have he : du P t = gap P t +
      (refU ip (P.run.u t) (P.run.v t)-refU ip (P.full.u t) (P.full.v t)) := by
    unfold du gap remPath residual
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (c.transverse g ht ha hh) hd)

lemma Control.slow_rate (c : Control h l H) (g : Ready P H) (ht : t ∈ Icc (θ/e) P.stop)
    (ha : 0 ≤ A) (hh : history P t A) :
    ∃ d, HasDerivWithinAt (dv P) d (Iic t) t ∧ ‖d‖ ≤ e*(c.L*(σ+A)) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := c.pair.motion g ht
  refine ⟨_,a.slow.sub b.slow,?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos P.param.1]
  exact mul_le_mul_of_nonneg_left (c.velocity P ht ha hh a b) P.param.1.le

end FoldExit.Transport
