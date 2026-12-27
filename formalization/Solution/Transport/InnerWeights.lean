module

public import Solution.Transport.OuterEstimate

@[expose] public section

/-! # Uniform growth weights on a compact interval in inner time -/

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
variable {α β : ℝ → ℝ} {Z : ℝ} {c : Control h l H}
variable {d : Factors c C}

lemma eta_unit (P : Paths h l e σ) : η e ≤ 1 := by
  by_contra! hh
  have hx := one_lt_pow₀ hh (by decide : (3:ℕ) ≠ 0)
  rw [eta_cube P.param.1] at hx
  exact P.unit.not_gt hx

def Factors.rate (d : Factors c C) (K : ℝ) := 1+K+c.meanCost C+c.slowCost*d.F
def Factors.innerCost (d : Factors c C) (K : ℝ) :=
  (d.outerCost+1)*Real.exp (d.rate K*K)

lemma Factors.rate_pos (d : Factors c C) (j : VelocityBounds ip.rp.fc C) (hk : 0 ≤ K) :
    0 < d.rate K := by
  have := c.mean_pos j
  have := c.slow_pos
  have := d.positive
  unfold rate
  positivity

lemma Factors.cost_le (d : Factors c C) (j : VelocityBounds ip.rp.fc C) (hk : 0 ≤ K) :
    d.outerCost+1 ≤ d.innerCost K :=
  le_mul_of_one_le_right (add_pos d.outer_pos one_pos).le
    (Real.one_le_exp_iff.mpr (mul_nonneg (d.rate_pos j hk).le hk))

def innerV (d : Factors c C) (K e σ s t : ℝ) :=
  ((d.outerCost+1)*σ)*Real.exp (d.rate K*(η e*(t-s)))

def innerA (d : Factors c C) (K e σ s t : ℝ) := d.F*innerV d K e σ s t / η e

structure CompactStep (P : Paths h l e σ) (K s t : ℝ) : Prop where
  pos : 0 ≤ K
  start : θ/e ≤ s
  le : s ≤ t
  stop : t ≤ P.stop
  span : η e*(t-s) ≤ K
  slope : ∀ x ∈ Icc s t, tangent P x ≤ K*η e

lemma CompactStep.weight (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (d : Factors c C) (hx : T ∈ Icc s t) :
    σ ≤ innerV d K e σ s T ∧ innerV d K e σ s T ≤ d.innerCost K*σ := by
  have hp := eta_positive P.param.1
  have hs := P.pos
  have hv := d.rate_pos j q.pos
  have ho := d.outer_pos
  have h₀ : 0 ≤ (d.outerCost+1)*σ := by positivity
  refine ⟨(le_mul_of_one_le_left hs.le (le_add_of_nonneg_left ho.le)).trans
    (le_mul_of_one_le_right h₀ (Real.one_le_exp_iff.mpr
      (mul_nonneg hv.le (mul_nonneg hp.le (sub_nonneg.mpr hx.1))))),?_⟩
  have hh := (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl s)) hp.le).trans q.span
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hv.le))
    h₀).trans_eq (by unfold Factors.innerCost; ring)

lemma CompactStep.size (q : CompactStep P K s t) (j : VelocityBounds ip.rp.fc C)
    (hs : SmallScale d e σ (d.innerCost K)) (hx : T ∈ Icc s t) :
    SizeConditions c e σ (innerA d K e σ s T) (innerV d K e σ s T) := by
  have hv := q.weight j d hx
  exact d.size P.param.1 P.pos hs.field hv.1
    ((mul_le_mul_of_nonneg_left hv.2 (sq_nonneg _)).trans hs.ratio) le_rfl (eta_unit P)

end FoldExit.Transport
