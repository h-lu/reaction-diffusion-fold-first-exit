module

public import Solution.Inner.CompactField

public section

/-! # Transfer from the scalar estimate to the fast field in X -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}

lemma Window.fast_graph (h : Window S J q₀ n e x z r H A a M)
    (u : SurfaceBounds ip.rp.fc U) (hs : allowed z r e a s)
    (hd : ‖r.v (fastTime z e s)-z.v‖ ≤ P*η e^2) :
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    ‖r.u t-g.U (avg (r.u t)) z.v‖ ≤ e*S.Y+U*(P*η e^2) := by
  intro g t
  obtain ⟨V,hv,_⟩ := h.actual (h.near hs)
  have h₁ := h.currentFrame hs
  have hx : ‖(avg (r.u t),r.v t)-(avg (r.u t),z.v)‖ ≤ P*η e^2 := by
    simpa [Prod.norm_def] using hd
  have ht := u.pair n (hist_mem.mp (domain_hist hv.path)) (hist_mem.mp (domain_hist h₁.valid)) hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g.U (avg (r.u t)) (r.v t)) _).trans
    (add_le_add hv.size ht.1)

lemma Window.graph_taylor (h : Window S J q₀ n e x z r H A a M)
    (hl : GraphRemainder ip L) (b : ℝ) :
    let g := buildChart ip.rp.fc n
    ‖g.U b z.v-resting g z-(b-critical g z) • phi g z‖ ≤ L*|b-critical g z|^2 ∧
      ‖phi g z‖ ≤ 5/4 := by
  intro g
  have hf : RootField ip n z.v := h.red.field z.T (right_mem_Icc.mpr h.red.red.1.le)
  refine ⟨?_,norm_deriv_graphU_a_le' ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ hf.graph_radius⟩
  have hr := hl.bound hf b
  dsimp only [Chart.lower] at hr
  rw [h.red.contact_low] at hr
  exact hr

lemma graph_sum {b f g : ℝ} {y u v φ : X} (h₁ : ‖u-v‖ ≤ b)
    (h₂ : ‖v-y-s • φ‖ ≤ f) (h₃ : |s-t| ≤ g) (hp : ‖φ‖ ≤ 5/4) :
    ‖u-y-t • φ‖ ≤ b+f+g*(5/4) := by
  rw [show u-y-t • φ = (u-v)+(v-y-s • φ)+(s-t) • φ by rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul h₃ hp (norm_nonneg _) ((abs_nonneg _).trans h₃)

end FoldExit.Inner
