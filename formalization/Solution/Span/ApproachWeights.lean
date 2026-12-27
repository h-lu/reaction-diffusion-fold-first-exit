module

public import Solution.Span.LateDamping

@[expose] public section

/-! # Outer barriers tied to the remaining slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}

structure FactorsX (B₀ : Bounds h a) where
  F : ℝ
  W : ℝ
  one : 1 ≤ F
  damp : B₀.meanX < dampingRate B.b*F
  slow : B₀.slowX*F < W/2

lemma factorsX_exists (B₀ : Bounds h a) : Nonempty (FactorsX B₀) := by
  have hp := Transport.damping_pos h.H.hb.1
  let F := max 1 (B₀.meanX / dampingRate B.b + 1)
  have hh := ((div_lt_iff₀' hp).mp (show B₀.meanX / dampingRate B.b < F from
    lt_max_of_lt_right (lt_add_one _)))
  exact ⟨⟨F,2*(B₀.slowX*F+1),le_max_left _ _,hh,by linarith⟩⟩

variable {d : FactorsX B₀}

lemma FactorsX.pos (d : FactorsX B₀) : 0 < d.F := one_pos.trans_le d.one
lemma FactorsX.rate (d : FactorsX B₀) : 0 < d.W := by
  linarith only [d.slow,mul_pos B₀.slowX_pos d.pos]

def FactorsX.cost (d : FactorsX B₀) := d.F*(2*Real.exp d.W)

lemma FactorsX.cost_pos (d : FactorsX B₀) : 0 < d.cost :=
  mul_pos d.pos (by positivity)

def vBar (d : FactorsX B₀) (Z ε σ t : ℝ) := 2*σ*Real.exp (d.W*(1-root Z ε t))
def aBar (d : FactorsX B₀) (Z ε σ t : ℝ) := d.F*vBar d Z ε σ t / root Z ε t

structure RangeX (d : FactorsX B₀) (Z ε σ t : ℝ) : Prop where
  pos : 0 < ε
  initial : 0 < σ
  rad : root Z ε t ∈ Icc (η ε) 1
  square : (d.cost*σ/η ε)^2 ≤ σ
  drift : ε*(d.cost*σ/η ε) ≤ σ

lemma RangeX.root_pos (g : RangeX d Z ε σ t) : 0 < root Z ε t :=
  (eta_positive g.pos).trans_le g.rad.1

lemma RangeX.vSize (g : RangeX d Z ε σ t) :
    σ < vBar d Z ε σ t ∧ vBar d Z ε σ t ≤ (2*Real.exp d.W)*σ := by
  have hs := g.initial
  have hp := d.rate
  have hr := g.root_pos
  refine ⟨(by linarith only [hs] : σ < 2*σ).trans_le (le_mul_of_one_le_right
    (by positivity) (Real.one_le_exp_iff.mpr (mul_nonneg hp.le (sub_nonneg.mpr g.rad.2)))),?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hp.le (sub_le_self _ hr.le))) (by positivity : 0 ≤ 2*σ)).trans_eq
      (by ring)

lemma RangeX.aSize (g : RangeX d Z ε σ t) : aBar d Z ε σ t ≤ d.cost*σ / root Z ε t :=
  div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left g.vSize.2 d.pos.le).trans_eq
    (mul_assoc _ _ _).symm) g.root_pos.le

lemma RangeX.room (g : RangeX d Z ε σ t) : Room ε σ (aBar d Z ε σ t) (vBar d Z ε σ t) := by
  have hv := g.initial.trans g.vSize.1
  have hm : vBar d Z ε σ t ≤ aBar d Z ε σ t :=
    (le_div_iff₀ g.root_pos).mpr ((mul_le_of_le_one_right hv.le g.rad.2).trans
      (le_mul_of_one_le_left hv.le d.one))
  have ha := g.aSize.trans (div_le_div_of_nonneg_left (mul_pos d.cost_pos g.initial).le
    (eta_positive g.pos) g.rad.1)
  exact ⟨g.vSize.1,hm,(pow_le_pow_left₀ (hv.le.trans hm) ha 2).trans
    (g.square.trans g.vSize.1.le),(mul_le_mul_of_nonneg_left ha g.pos.le).trans
    (g.drift.trans g.vSize.1.le)⟩

lemma RangeX.mono (g : RangeX d Z ε σ t) (_g' : RangeX d Z ε σ s) (hs : s ≤ t) :
    aBar d Z ε σ s ≤ aBar d Z ε σ t := by
  have hr : root Z ε t ≤ root Z ε s :=
    Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hs g.pos.le) _)
  have hv : vBar d Z ε σ s ≤ vBar d Z ε σ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) d.rate.le))
      (mul_nonneg (by norm_num) g.initial.le)
  exact div_le_div₀ (mul_pos d.pos (g.initial.trans g.vSize.1)).le
    (mul_le_mul_of_nonneg_left hv d.pos.le) g.root_pos hr

end FoldExit.Span
