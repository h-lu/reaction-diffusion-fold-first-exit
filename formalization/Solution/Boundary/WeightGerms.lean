module

public import Solution.Boundary.ProductTest

@[expose] public section

/-! # Translating the endpoint identities into the frozen derivative tests -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Expansion

def tested (fast : Bool) (d : ℕ) := if fast then 2 else d

lemma smooth_weight {y : Plane} (hf : smoothNear p.f y) (hg : smoothNear ψ y)
    (fast : Bool) (d : ℕ) : smoothNear (Principal.weight p fast d ψ) y := by
  filter_upwards [hf,hg] with x hx hy
  have hp (φ : Reaction) (hφ : ContDiffAt ℝ ∞ φ (x.1,x.2,0)) (a : State) :
      ContDiffAt ℝ ∞ (partialR φ a) (x.1,x.2,0) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hh (j : ℕ) : ContDiffAt ℝ ∞ (Principal.hessian j ψ) (x.1,x.2,0) := by
    unfold Principal.hessian
    split_ifs <;> exact hp _ (hp _ hy _) _
  cases fast
  · exact (contDiffAt_const.mul (hh d)).mul ((hp _ hx (0,1,0)).pow d)
  exact hh 2

lemma dy_near (hr : Entry.RegularPoint p B.b) (hy : dy p.f (state p B) ≠ 0) :
    ∀ᶠ x in 𝓝 (Entry.point p B.b), zeroParam (dy p.f) x ≠ 0 := by
  have hs := (point_smooth hr).self_of_nhds.1.self_of_nhds
  have hc : ContDiffAt ℝ ∞ (dy p.f) (state p B) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  have ht : Tendsto (fun y : Plane => (y.1,y.2,(0:ℝ))) (𝓝 (Entry.point p B.b)) (𝓝 (state p B)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  exact ht.eventually (hc.continuousAt.eventually (eventually_ne_nhds hy))

lemma weight_iff {y : Plane} (hy : zeroParam (dy p.f) y ≠ 0)
    (hφ : smoothNear φ y) (fast : Bool) (d : ℕ) :
    zeroParam (Principal.weight p fast d φ) y = 0 ↔ testD (tested fast d) (zeroParam φ) y = 0 := by
  rw [twice_at_zero hφ]
  have hc : (if d = 1 then (2:ℝ) else 1) ≠ 0 := by split <;> norm_num
  unfold zeroParam at *
  cases fast
  · simp only [Principal.weight,tested,ite_eq_right Bool.false_ne_true,mul_eq_zero,hc,
      pow_ne_zero d hy,or_false,false_or]
  rfl

def excluded (p : Model) (B : Box) (i : ℕ) :=
  ∀ᶠ x in 𝓝 (Entry.point p B.b), testD i (Entry.slow p) x = 0 ∧
    testD i (Entry.fast p) x * du (Entry.slow p) x = 0

theorem failure_excludes (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hn : ¬ PositiveIndex.Witness h d fast) :
    excluded p B (tested fast d) := by
  have hi := invisible_of_failure J hw hn
  have hf := weight_regular h.W.region h.W.region.fast fast d
  have hg := weight_regular h.W.region h.W.region.slow fast d
  have hs := (point_smooth J.reg).self_of_nhds
  have h₁ := slow_vanishes ha J hw hy hf hg hi
  have h₂ := product_vanishes ha J hw hy hf hg (smooth_weight hs.1 hs.2 fast d) hi
  filter_upwards [point_smooth J.reg,dy_near J.reg hy,h₁,h₂] with x hx hd he hh
  refine ⟨(weight_iff hd hx.2 fast d).mp he,?_⟩
  rcases mul_eq_zero.mp hh with hf'|hg'
  · exact mul_eq_zero_of_left ((weight_iff hd hx.1 fast d).mp hf') _
  exact mul_eq_zero_of_right _ ((at_zero_dx hx.2.self_of_nhds).trans hg')

end FoldExit.Boundary
