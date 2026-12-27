module

public import Solution.SmoothGraph.ExtendedSpeed

@[expose] public section

/-! # Identities for the derivatives used in the observation coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction
open FoldExit.Inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → ℝ × X → E} {x x' : ℝ × X} {hL : 0 < p.L} {B D : ℝ}
variable {fc : FoldChartParams p} {z : Contact}

abbrev meanMap (fc : FoldChartParams p) := extended fc.fb.hL fc.fb.gp
abbrev fastMap (fc : FoldChartParams p) := jointGraph fc.fb.hL fc.fb.gp
abbrev base (fc : FoldChartParams p) (n : ℕ) (z : Contact) :=
  (critical (buildChart fc n) z,z.v)

lemma velocity_variations (hx : base fc n z ∈ Inner.domain fc.fb.gp) :
    κ p n (buildChart fc n) z = vary (vary (meanMap fc)) n (base fc n z) / 2 ∧
    cubic p n (buildChart fc n) z = vary (vary (vary (meanMap fc))) n (base fc n z) / 6 := by
  have hv := hist_mem.mp (domain_hist hx)
  change ‖z.v‖ < fc.fb.gp.R_g at hv
  have hh := mean_jets (extended_control fc.fb.hL fc.fb.gp) hv n (critical (buildChart fc n) z)
  have he := extended_mean fc.fb.hL n (a := critical (buildChart fc n) z) (v := z.v) (gp := fc.fb.gp) hx
  rw [he.iteratedDeriv_eq 2,he.iteratedDeriv_eq 3] at hh
  unfold base meanMap
  rw [hh.1,hh.2]
  exact ⟨rfl,rfl⟩

lemma velocity_direction (hx : base fc n z ∈ Inner.domain fc.fb.gp) (w : X) :
    Av p n (buildChart fc n) z w = fderiv ℝ (meanMap fc n) (base fc n z) (0,w) := by
  obtain ⟨C,hc,h⟩ := speed_regular fc.fb.hL fc.fb.gp
  have hd := (h n _ hx).diff (by decide)
  rw [meanMap,(extended_eq fc.fb.hL n hx).fderiv_eq]
  exact congrArg (fun L : X →L[ℝ] ℝ => L w) (second_partial hd)

lemma null_direction (hx : base fc n z ∈ Inner.domain fc.fb.gp) :
    phi (buildChart fc n) z = vary (fastMap fc) n (base fc n z) := by
  obtain ⟨C,hc,h⟩ := surface_control fc.fb.hL fc.fb.gp
  exact (vary_eq (f := fastMap fc) (n := n) (a := critical (buildChart fc n) z)
    ((h n _ (domain_hist hx)).diff (by decide))).symm

lemma section_direction (hx : base fc n z ∈ Inner.domain fc.fb.gp) (B : Box) (w : X) :
    sectionD (buildChart fc n) z B w =
      fderiv ℝ (fastMap fc n) (B.ρ,z.v) (0,w) := by
  obtain ⟨K,h⟩ := surface_bounds fc
  exact surface_v ((h.point n B.ρ (hist_mem.mp (domain_hist hx))).diff (by decide)) w

lemma precise_three (h : precise gp f) (hj : controlled gp f 4) :
    precise gp (vary f) ∧ precise gp (vary (vary f)) ∧ precise gp (vary (vary (vary f))) := by
  have h₁ := h.vary_step hj (by decide)
  have h₂ := h₁.vary_step hj.vary_step (by decide)
  exact ⟨h₁,h₂,h₂.vary_step hj.vary_step.vary_step (by decide)⟩

end FoldExit.SmoothGraph
