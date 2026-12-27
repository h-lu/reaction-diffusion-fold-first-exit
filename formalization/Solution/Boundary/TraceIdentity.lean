module

public import Solution.Boundary.EndpointCalculus

@[expose] public section

/-! # Two scalar identities at an endpoint of prescribed slow curvature -/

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

def slope (p : Model) (φ : Reaction) (z : State) :=
  fderiv ℝ φ z (-p.f z,0,0)

def constrained (p : Model) (φ ψ : Reaction) (z : State) (a c : ℝ) :=
  ∃ b : ℝ, ψ z * a + φ z * b = 0 ∧
    slope p ψ z * a + ψ z * c +
      (slope p φ z * b + φ z * (-(dx p.g z * a + dx p.f z * b))) = 0

lemma left_product (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C 0 u v) (w : X) :
    atLeft hl (mulX p (react p φ 0 u v) w) = φ (pair hl u v) * atLeft hl w := by
  rw [atLeft_apply,value_mulX hl _ _ (edge_mem hl),react_value hl hf hr (edge_mem hl)]
  rfl

lemma constraint (hl : 0 < p.L) (hf : regularOn φ δ) (hg : regularOn ψ δ)
    (hF : regularOn p.f δ) (hG : regularOn p.g δ) (hr : Range p δ C 0 u v)
    (hu : lap p u (-react p p.f 0 u v)) (hv : lap p v v') (he : atLeft hl v' = 0)
    (hw : lap p w w')
    (hz : lap p z (-(mulX p (react p (dx p.g) 0 u v) w + mulX p (react p (dx p.f) 0 u v) z)))
    (hi : ∀ t ∈ domK p, let y : State := (value p u t,value p v t,0)
      ψ y * value p w t + φ y * value p z t = 0) :
    constrained p φ ψ (pair hl u v) (atLeft hl w) (atLeft hl w') := by
  have hs : pair hl u v ∈ domain δ := hr.inside hl (edge p)
  have ha := second_factor hl hu hv hw ((hg _ hs).differentiableAt (by simp))
  have hb := second_factor hl hu hv hz ((hf _ hs).differentiableAt (by simp))
  have h₀ : pair hl (-react p p.f 0 u v) v' = (-p.f (pair hl u v),0,0) := by
    rw [pair,map_neg,he,atLeft_apply,react_value hl hF hr (edge_mem hl)]
    rfl
  have h₂ := (ha.add hb).zero (by dsimp only [sample]; rw [add_zero]; exact hi _ (edge_mem hl))
    (by
      filter_upwards [Ioo_mem_nhdsGT hl] with t ht
      exact hi _ (show edge p+t ∈ domK p from
        ⟨le_add_of_nonneg_right ht.1.le,by unfold edge; linarith only [ht.2]⟩))
  rw [h₀,map_neg,map_add,left_product hl (hG.partial (1,0,0)) hr,
    left_product hl (hF.partial (1,0,0)) hr] at h₂
  exact ⟨_,hi _ (edge_mem hl),h₂⟩

lemma ball_constraint (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ht : tiny p B.b b x)
    (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hi : reduces ip.rp.fc.fb.hL B m (down p x.2) φ ψ)
    (hv : lap p (down p x.2) v') (he : atLeft ip.rp.fc.fb.hL v' = 0)
    (hw : lap p (gradient p B m (down p x.2)) w') :
    constrained p φ ψ (pair ip.rp.fc.fb.hL (rest p m x) (down p x.2))
      (atLeft ip.rp.fc.fb.hL (gradient p B m (down p x.2))) (atLeft ip.rp.fc.fb.hL w') := by
  have hh := data h hx
  have hr : Range p h.R ip.R_inc 0 (rest p m x) (down p x.2) :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hh.stationary,hh.size.le⟩
  exact constraint ip.rp.fc.fb.hL hf hg h.W.region.fast h.W.region.slow hr
    (rest_lap h hx) hv he hw (propagated_lap h hx ht) fun _ hy =>
      hi.pointwise h hx hf hg hy

end FoldExit.Boundary
