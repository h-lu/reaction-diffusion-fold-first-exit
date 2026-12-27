module

public import Solution.Boundary.EndpointProfiles

public section

/-! # Excluding simultaneous nonzero fast forcing and slow coupling -/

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

lemma target_near {P : State → Prop} (he : ∀ᶠ y in sweep, P (target p B (request y).1)) :
    ∀ᶠ x in 𝓝 (Entry.point p B.b), P (x.1,x.2,0) := by
  have ht := sweep_neighborhood (P:=fun x => P (target p B x)) he
  have hc : Tendsto (fun x : Plane => x - Entry.point p B.b)
      (𝓝 (Entry.point p B.b)) (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun x : Plane => x) (𝓝 (Entry.point p B.b)) (𝓝 (Entry.point p B.b))
        from tendsto_id).sub_const (Entry.point p B.b)
  filter_upwards [hc.eventually ht] with x hx
  simpa only [target,Entry.point,Prod.fst_sub,Prod.snd_sub,add_sub_cancel] using hx

lemma realizesTrace.active (ha : realizesTrace p B φ ψ 1 0) :
    ∀ᶠ x in 𝓝 (Entry.point p B.b), ∃ a ≠ (0:ℝ), ∃ c, constrained p φ ψ (x.1,x.2,0) a c := by
  obtain ⟨a,c,ha,_,he⟩ := ha
  apply target_near (P:=fun z => ∃ a ≠ (0:ℝ), ∃ c, constrained p φ ψ z a c)
  filter_upwards [he,ha.eventually (eventually_ne_nhds one_ne_zero)] with y hy hn
  exact ⟨a y,hn,c y,hy⟩

lemma slope_zero {z : State} (he : dx ψ z = 0) : slope p ψ z = 0 := by
  have hh : (-p.f z,(0:ℝ),(0:ℝ)) = (-p.f z) • ((1,0,0) : State) := by simp
  rw [slope,hh,map_smul,show fderiv ℝ ψ z (1,0,0) = 0 from he,smul_zero]

lemma constrained.product {y : State} (h : constrained p φ ψ y a c)
    (ha : a ≠ 0) (hz : ψ y = 0) (hd : dx ψ y = 0) :
    φ y * dx p.g y = 0 := by
  obtain ⟨b,h₁,h₂⟩ := h
  by_cases hf : φ y = 0
  · rw [hf,zero_mul]
  rw [hz,zero_mul,zero_add] at h₁
  have hb := (mul_eq_zero.mp h₁).resolve_left hf
  rw [slope_zero (p:=p) hd,hz,hb] at h₂
  exact (mul_eq_zero.mp (show (φ y * dx p.g y)*a = 0 by linear_combination -h₂)).resolve_right ha

lemma partial_zero {y : Plane} (hs : Expansion.smoothNear ψ y)
    (hz : ∀ᶠ x in 𝓝 y, zeroParam ψ x = 0) :
    ∀ᶠ x in 𝓝 y, zeroParam (dx ψ) x = 0 := by
  have he : zeroParam ψ =ᶠ[𝓝 y] Entry.line 0 0 := hz.mono fun _ hx => by simp [Entry.line,hx]
  have hd := Entry.du_congr he
  rw [Entry.line_du] at hd
  filter_upwards [hd,hs] with x hx ht
  exact (at_zero_dx ht).symm.trans hx

theorem product_vanishes (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hs : Expansion.smoothNear ψ (Entry.point p B.b))
    (hi : invisible ip.rp.fc.fb.hL B m φ ψ) :
    ∀ᶠ x in 𝓝 (Entry.point p B.b), zeroParam φ x * zeroParam (dx p.g) x = 0 := by
  obtain ⟨F⟩ := frame_exists h W hy 1 0
  have hz := slow_vanishes ha J hw hy hf hg hi
  have hd := partial_zero hs hz
  filter_upwards [(F.realizes ha J hw hf hg hi).active,hz,hd] with x hx hz' hd'
  obtain ⟨a,h₁,c,h₂⟩ := hx
  exact h₂.product h₁ hz' hd'

end FoldExit.Boundary
