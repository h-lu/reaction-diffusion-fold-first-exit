module

public import Solution.Profiles.ActiveValue

public section

/-! # Pass the terminal condition to points where both weights may vanish -/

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


variable (F : Boundary.Frame ip B m a c)


lemma terminal (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (ht : t ∈ domK p) (hd : determinant (rows F t (flat B.b)) ≠ 0)
    (hf : active p B (zeroParam φ)) (hz : at_active ip.rp.fc.fb.hL B m φ t) :
    endData ip.rp.fc.fb.hL B m t := by
  intro A hA
  obtain ⟨M,hM,hm⟩ := adjust_bound F h.hh hA
  obtain ⟨C,_,hc⟩ := density_bound ha J hw hM
  have hn := near_regular J hw
  have hi := adjust_stays F (hn.and (hc.and hz))
  filter_upwards [hn,hi,near_rank F h W ht hd] with v hv hi hr hb he
  have ho := observe_open F hv ht hr
  rw [he] at ho
  have hu : ∃ᶠ y in 𝓝 (0:Plane), zeroParam φ (observe F v t y) ≠ 0 := by
    rw [← frequently_map (m:=observe F v t) (P:=fun y => zeroParam φ y ≠ 0),ho]
    intro hh
    exact hf (hh.mono fun _ hy => not_not.mp hy)
  let S := {y : Plane | zeroParam φ (observe F v t y) ≠ 0}
  have : (𝓝[S] (0:Plane)).NeBot := frequently_iff_neBot.mp hu
  refine stopped_limit hw hv ((adjust_limit F v).mono_left (nhdsWithin_le_nhds (s:=S))) ht (C:=C) ?_
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,(hm v hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hq hs
  exact ⟨hy.1,hy.2.1 hq,hy.2.2 hs⟩

lemma active_fast (J : Upper.Context h) (hy : transversal p B.b) (hs : Separate p B d) :
    active p B (zeroParam (Principal.weight p false d p.f)) := by
  intro hn
  apply hs.fast
  filter_upwards [hn,Expansion.point_smooth J.reg,dy_near J.reg hy] with y he hh hd
  exact (weight_iff hd hh.1 false d).mp he

end FoldExit.Profiles
