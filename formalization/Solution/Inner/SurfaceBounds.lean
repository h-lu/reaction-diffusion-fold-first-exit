module

public import Solution.Inner.NormalBalance
public import Solution.Inner.LinearTaylor

@[expose] public section

/-! # Joint Lipschitz estimates for the graph and its derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

structure SurfaceBounds (fc : FoldChartParams p) (K : ℝ) : Prop where
  one : 1 ≤ K
  jets : ∀ n, ∀ x ∈ histSet fc.fb.gp, JetBound 4 (surface (buildChart fc n)) x K

theorem surface_bounds (fc : FoldChartParams p) : ∃ K, SurfaceBounds fc K := by
  obtain ⟨M,hM,hm⟩ := graph_regular fc.fb.hL fc.fb.gp
  refine ⟨M,hM,?_⟩
  intro n x hx
  change JetBound 4 (jointGraph fc.fb.hL fc.fb.gp n) x M
  exact ⟨hM,(contDiffAt_graphU_five fc.fb.hL fc.fb.gp n x.1
    (hist_mem.mp hx)).of_le (by norm_num),fun j hj hj' => (hm n x hx j hj hj').1⟩

lemma SurfaceBounds.point (h : SurfaceBounds fc K) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < fc.fb.gp.R_g) :
    JetBound 4 (surface (buildChart fc n)) (a,v) K := h.jets n _ (hist_mem.mpr hv)

lemma SurfaceBounds.pair (h : SurfaceBounds fc K) (n : ℕ)
    (hv : ‖v‖ < fc.fb.gp.R_g) (hw : ‖w‖ < fc.fb.gp.R_g)
    (hd : ‖(a,v)-(b,w)‖ ≤ d) :
    let g := buildChart fc n
    ‖g.U a v - g.U b w‖ ≤ K*d ∧
    ‖fderiv ℝ (surface g) (a,v) - fderiv ℝ (surface g) (b,w)‖ ≤ K*d := by
  have hc : Convex ℝ (histSet fc.fb.gp) := by
    exact convex_univ.prod (convex_ball 0 _)
  have ht := mul_le_mul_of_nonneg_left hd (zero_le_one.trans h.one)
  have h₁ : (a,v) ∈ histSet fc.fb.gp := hist_mem.mpr hv
  have h₂ : (b,w) ∈ histSet fc.fb.gp := hist_mem.mpr hw
  have hj := fun x hx => (h.jets n x hx).derivative
  exact ⟨(JetBound.lipschitz hc (h.jets n) (by decide) h₂ h₁).trans ht,
    (JetBound.lipschitz hc hj (by decide) h₂ h₁).trans ht⟩

def alongSurface (g : Chart) (a : ℝ) (v f V : X) :=
  f - fderiv ℝ (surface g) (a,v) (avg f,V)

lemma alongSurface_eq (hd : DifferentiableAt ℝ (surface g) (a,v)) (f V : X) :
    alongSurface g a v f V = transverse g a v f - fderiv ℝ (g.fluct a) v V := by
  unfold alongSurface transverse
  rw [show (avg f,V) = avg f • ((1:ℝ),(0:X)) + ((0:ℝ),V) by simp,
    map_add,map_smul,surface_a hd,surface_v hd]
  abel

end FoldExit.Inner
