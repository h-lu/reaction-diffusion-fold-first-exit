module

public import Solution.Span.FenceJoin

@[expose] public section

/-! # Uniform envelopes on a compact interval of the inner time -/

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
variable {d : FactorsX B₀}

def FactorsX.growth (d : FactorsX B₀) (K : ℝ) := 1+K+B₀.meanX+B₀.slowX*d.F

def FactorsX.core (d : FactorsX B₀) (K : ℝ) := (d.cost+1)*Real.exp (d.growth K*K)

lemma FactorsX.growth_pos (d : FactorsX B₀) (hk : 0 ≤ K) : 0 < d.growth K := by
  have := B₀.meanX_pos
  have := B₀.slowX_pos
  have := d.pos
  unfold growth
  positivity

lemma FactorsX.core_pos (d : FactorsX B₀) (K : ℝ) : 0 < d.core K :=
  mul_pos (add_pos d.cost_pos one_pos) (Real.exp_pos _)

def vCore (d : FactorsX B₀) (K ε σ c t : ℝ) :=
  ((d.cost+1)*σ)*Real.exp (d.growth K*(η ε*(t-c)))
def aCore (d : FactorsX B₀) (K ε σ c t : ℝ) := vCore d K ε σ c t / η ε

structure Core (d : FactorsX B₀) (r : Run) (K ε σ c T : ℝ) : Prop where
  pos : 0 ≤ K
  eps : 0 < ε
  unit : η ε ≤ 1
  init : 0 < σ
  small : Narrow B₀ ε
  square : (d.core K*σ/η ε)^2 ≤ σ
  drift : ε*(d.core K*σ/η ε) ≤ σ
  span : η ε*(T-c) ≤ K
  slope : ∀ t ∈ Icc c T, slopeAt ip r t ≤ K*η ε

lemma Core.weight (g : Core d r K ε σ c T) (ht : t ∈ Icc c T) :
    σ < vCore d K ε σ c t ∧ vCore d K ε σ c t ≤ d.core K*σ := by
  have hp := eta_positive g.eps
  have hs := g.init
  have hv := d.growth_pos g.pos
  have ho := d.cost_pos
  have h₀ : 0 ≤ (d.cost+1)*σ := by positivity
  refine ⟨(lt_mul_of_one_lt_left hs (lt_add_of_pos_left _ ho)).trans_le
    (le_mul_of_one_le_right h₀ (Real.one_le_exp_iff.mpr
      (mul_nonneg hv.le (mul_nonneg hp.le (sub_nonneg.mpr ht.1))))),?_⟩
  have hh := (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl c)) hp.le).trans g.span
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hv.le))
    h₀).trans_eq (by unfold FactorsX.core; ring)

lemma Core.room (g : Core d r K ε σ c T) (ht : t ∈ Icc c T) :
    Room ε σ (aCore d K ε σ c t) (vCore d K ε σ c t) := by
  have hp := eta_positive g.eps
  have hv := g.init.trans (g.weight ht).1
  have hh := le_div_self hv.le hp g.unit
  have ha := div_le_div_of_nonneg_right (g.weight ht).2 hp.le
  exact ⟨(g.weight ht).1,hh,((pow_le_pow_left₀ (hv.le.trans hh) ha 2).trans g.square).trans
    (g.weight ht).1.le,((mul_le_mul_of_nonneg_left ha g.eps.le).trans g.drift).trans
    (g.weight ht).1.le⟩

lemma Core.monotone (g : Core d r K ε σ c T) : Monotone (aCore d K ε σ c) := by
  have hp := eta_positive g.eps
  have hv := d.growth_pos g.pos
  have := d.cost_pos
  have := g.init
  intro x y hxy
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub hxy (le_refl c))
      hp.le) hv.le)) (by positivity : 0 ≤ (d.cost+1)*σ)) hp.le

end FoldExit.Span
