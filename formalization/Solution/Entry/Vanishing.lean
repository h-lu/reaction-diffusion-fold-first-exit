module

public import Solution.Entry.Partial

@[expose] public section

/-! # Vanishing of all three tests for a locally affine feedback -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

lemma du_congr (h : f =ᶠ[𝓝 x] g) : du f =ᶠ[𝓝 x] du g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have ht : Tendsto (fun t => (t,y.2)) (𝓝 y.1) (𝓝 y) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact ((show f =ᶠ[𝓝 y] g from hy).comp_tendsto ht).deriv_eq

lemma dv_congr (h : f =ᶠ[𝓝 x] g) : dv f =ᶠ[𝓝 x] dv g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have ht : Tendsto (fun t => (y.1,t)) (𝓝 y.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ((show f =ᶠ[𝓝 y] g from hy).comp_tendsto ht).deriv_eq

lemma test_congr (h : f =ᶠ[𝓝 x] g) (i : ℕ) :
    testD i f =ᶠ[𝓝 x] testD i g := by
  unfold testD
  split
  · exact dv_congr (dv_congr h)
  split
  · exact du_congr (dv_congr h)
  exact du_congr (du_congr h)

def line (a b : ℝ) (x : ℝ × ℝ) := a+b*x.2

lemma line_du (a b : ℝ) : du (line a b) = fun _ => 0 := by
  funext y
  exact (hasDerivAt_const y.1 (a+b*y.2)).deriv

lemma line_dv (a b : ℝ) : dv (line a b) = fun _ => b := by
  funext y
  exact (((hasDerivAt_id' y.2).const_mul b).const_add a).deriv.trans (mul_one b)

lemma line_test (a b : ℝ) (i : ℕ) : testD i (line a b) = fun _ => 0 := by
  unfold testD
  rw [line_du,line_dv]
  split
  · exact funext fun y => (hasDerivAt_const y.2 b).deriv
  split
  · exact funext fun y => (hasDerivAt_const y.1 b).deriv
  exact funext fun y => (hasDerivAt_const y.1 (0:ℝ)).deriv

lemma vanishes (h : affineEntry p B) (i : ℕ) : ¬ detects p B i := by
  obtain ⟨a,b,h⟩ := h
  have he : slow p =ᶠ[𝓝 (center p B.b,B.b)] line a b := h
  have hu := du_congr he
  have ht := test_congr he i
  rw [line_du] at hu
  rw [line_test] at ht
  exact fun hd => hd.elim (fun h₁ => h₁ ht) (fun h₁ => h₁.2 hu)

lemma affine_none (h : affineEntry p B) : index p B = none := by
  simp only [index,vanishes h,↓reduceIte]

end FoldExit.Entry
