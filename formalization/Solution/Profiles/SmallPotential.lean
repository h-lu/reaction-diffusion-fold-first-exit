module

public import Solution.Profiles.SpatialEquation

public section

/-! # Uniformly small potential for large spatial frequencies -/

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


lemma near_sites (J : Upper.Context h) {G : Plane → Prop}
    (hg : ∀ᶠ y in 𝓝 (Entry.point p B.b), G y) :
    ∀ᶠ v in nearMean B.b, ∀ t ∈ domK p, G (site p m (down p v) t) := by
  obtain ⟨δ,hδ,hg'⟩ := scalar_radius ip.rp.fc.fb.hL hg
  have hv := Density.down_limit (p:=p) h.hh (show Tendsto id (nearMean B.b) (nearMean B.b) from tendsto_id)
  have hu := (Memory.lower_at_flat J.box.layer).1.tendsto.comp hv
  rw [(Memory.lower_at_flat J.box.layer).2] at hu
  filter_upwards [small_fields (B:=B) hu hv hδ] with v hv t ht
  simpa only [mix,sub_zero,one_smul,zero_smul,add_zero,site,Function.comp_apply,id_eq]
    using hg' hv hv 0 (left_mem_Icc.mpr zero_le_one) t ht

lemma small_potential (J : Upper.Context h) :
    ∀ᶠ j in atTop, ∀ᶠ v in nearMean B.b, ∀ t ∈ domK p,
      -zeroParam (dx p.f) (site p m (down p v) t) / μ p j ∈ Icc (0:ℝ) (1/16) := by
  have hs : ContDiffAt ℝ ∞ p.f (state p B) :=
    contDiffAt_f_reaction J.reg.smooth.self_of_nhds.1
  have hc : ContDiffAt ℝ ∞ (dx p.f) (state p B) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  have ht : Tendsto (fun y : Plane => (y.1,y.2,(0:ℝ))) (𝓝 (Entry.point p B.b)) (𝓝 (state p B)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  have hd : Tendsto (fun y => -zeroParam (dx p.f) y) (𝓝 (Entry.point p B.b))
      (𝓝 (dissipation p B.b)) := (hc.continuousAt.tendsto.comp ht).neg
  have hp := h.W.slope
  filter_upwards [(frequency_limit ip.rp.fc.fb.hL).eventually
    (eventually_gt_atTop (16*(dissipation p B.b+1)))] with j hj
  apply near_sites J (G:=fun y => -zeroParam (dx p.f) y / μ p j ∈ Icc (0:ℝ) (1/16))
  filter_upwards [hd.eventually_const_le hp,hd.eventually_le_const (lt_add_one _)] with y hy he
  have hm : 0 < μ p j := by linarith
  exact ⟨div_nonneg hy hm.le,(div_le_iff₀ hm).mpr (by linarith)⟩

end FoldExit.Profiles
