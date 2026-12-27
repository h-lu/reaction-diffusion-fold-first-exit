module

public import Solution.Inner.CubicTaylor

public section

/-! # First order approximation in a Banach space with uniform remainder -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma JetBound.lower {j : ℕ} (h : JetBound k f x B) (hj : j ≤ k) :
    JetBound j f x B :=
  ⟨h.one,h.smooth.of_le (by exact_mod_cast hj),fun _ hi hij => h.bound _ hi (hij.trans hj)⟩

lemma JetBound.diff (h : JetBound k f x B) (hk : 0 < k) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by exact_mod_cast hk.ne')

lemma JetBound.lipschitz {S : Set E} (hc : Convex ℝ S) {y : E}
    (h : ∀ z ∈ S, JetBound k f z B) (hk : 0 < k) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x‖ ≤ B*‖y-x‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le (fun _ hz => (h _ hz).diff hk)
    (fun _ hz => (h _ hz).first hk) hx hy

lemma JetBound.linear_error {S : Set E} (hc : Convex ℝ S) {d : E}
    (h : ∀ z ∈ S, JetBound k f z B) (hk : 2 ≤ k) (hx : x ∈ S) (hy : x+d ∈ S) :
    ‖f (x+d) - f x - fderiv ℝ f x d‖ ≤ B*‖d‖^2 := by
  have hd : ∀ z ∈ S, JetBound 1 (fderiv ℝ f) z B :=
    fun _ hz => ((h _ hz).lower hk).derivative
  exact norm_taylor_rem_of_D2 hc (h _ hx).nonneg
    (fun _ hz => (h _ hz).diff (by omega)) (fun _ hz => (hd _ hz).diff one_pos)
    (fun _ hz => (hd _ hz).first le_rfl) hx hy

lemma jet_apply {v : E} (h : JetBound k f x B) (hk : 0 < k) :
    ‖fderiv ℝ f x v‖ ≤ B * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (h.first hk) v

end FoldExit.Inner
