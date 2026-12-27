module

public import Solution.Profiles.TriangularInverse

@[expose] public section

/-! # The slow state as a function of fast displacement and negative Laplacian -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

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

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}

structure SlowValue (p : Model) (B : Box) where
  shift : Plane → ℝ
  zero : shift 0 = 0
  regular : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ ∞ shift x
  equation : ∀ᶠ x in 𝓝 (0:Plane), p.f (Boundary.target p B (x.1,shift x)) = x.2

lemma at_center (h : Setup ip B m E b θ I) : p.f (state p B) = 0 := by
  have h₀ := h.H.hb
  have hr := (roots_unique ip.rp.fc h₀.1
    (lt_min (h₀.2.trans_le ip.rp.hb_max_Vc) (h₀.2.trans_le ip.rp.hb_max_Ac))).1
  exact (show center p B.b ∈ roots p B.b by rw [hr]; exact mem_singleton _).2

lemma slow_value (J : Upper.Context h) (hy : transversal p B.b) : Nonempty (SlowValue p B) := by
  let G := p.f ∘ Boundary.target p B
  have hg : G 0 = 0 := by
    simpa only [G,Boundary.target,Function.comp_apply,Prod.fst_zero,Prod.snd_zero,add_zero,state]
      using at_center h
  have hc : ∀ᶠ y in 𝓝 (0:Plane), ContDiffAt ℝ ∞ G y := by
    have ht : Tendsto (fun y : Plane => Entry.point p B.b + y) (𝓝 0)
        (𝓝 (Entry.point p B.b)) := by
      have hh := (continuous_const (y:=Entry.point p B.b) |>.add (continuous_id' (X:=Plane))).tendsto 0
      simpa only [Pi.add_apply,add_zero] using! hh
    filter_upwards [ht.eventually J.reg.smooth] with y hh
    have hd : ContDiffAt ℝ ∞ p.f (Boundary.target p B y) := contDiffAt_f_reaction hh.1
    exact hd.comp y (show ContDiffAt ℝ ∞ (Boundary.target p B) y by unfold Boundary.target; fun_prop)
  have hd : dv G 0 ≠ 0 := by
    have hh : ContDiffAt ℝ ∞ p.f (state p B) := contDiffAt_f_reaction J.reg.smooth.self_of_nhds.1
    have h₁ : HasDerivAt (fun t => Boundary.target p B (0,t)) ((0,1,0) : State) 0 := by
      simpa only [Boundary.target,add_zero] using
        (hasDerivAt_const (0:ℝ) (center p B.b)).prodMk
          (((hasDerivAt_id' (0:ℝ)).const_add B.b).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
    have he : Boundary.target p B (0,0) = state p B := by simp [Boundary.target,state]
    have hf := (hh.differentiableAt (by simp)).hasFDerivAt
    rw [← he] at hf
    have hu : dv G 0 = dy p.f (state p B) := by
      have ht := hf.comp_hasDerivAt 0 (f:=fun t => Boundary.target p B (0,t)) (l:=p.f) h₁
      rw [he] at ht
      exact ht.deriv
    rw [hu]
    exact hy
  obtain ⟨H,hz,he⟩ := solve_second hg hc hd
  exact ⟨⟨H,hz,he.mono fun _ hi => hi.1,he.mono fun _ hi => hi.2⟩⟩

end FoldExit.Profiles
