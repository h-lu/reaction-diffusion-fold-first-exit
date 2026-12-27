module

public import Solution.SmoothInput.UniformComparison

public section

/-! # Placing a large-rank test in every nonempty open subset -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}

lemma Tests.dense (A : Tests p b E U F R) (k : ℕ) (hd : 0 < δ) :
    Dense (interior {u : ↥(arena p b U) | tested p E F R k δ (point u)}) := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨z,hz,hf,hu,P,hp,hy⟩ := polynomial_patch A.area hv hn 0
  obtain ⟨hs,α,hα,hH⟩ := A.polynomial (z 0) hu hz.1 hf
  obtain ⟨H,hH',hH₁,hH₂⟩ := (hH.and ((boost_near A.length hα.le hp).and
    (eventually_gt_atTop p.h))).exists
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨i,hi,hs',ha⟩ := ((eventually_ge_atTop k).and (hs.and (hH' _ hd'))).exists
  have ht := (wave_small A.length hH₂ hα.le 1).const_add (z 0)
  rw [add_zero] at ht
  obtain ⟨n,hn,h₀,hb,he,hc,hs₁⟩ := ((eventually_ge_atTop k).and
    ((eventually_gt_atTop 0).and (hH₁.and ((pair_omega A.order hf H α).and
      (ha.and (ht.eventually (hs' _ hu hz.1 _ hd'))))))).exists
  obtain ⟨y,hy',he'⟩ := hy _ hb (boost_mem hz h₀ H α)
  rw [boost_base] at he'
  have hm : avg (z 0+wave p H n 1 α) = b := he' ▸ y.val.property.1
  have hu' : z 0+wave p H n 1 α ∈ U := he' ▸ y.property
  have he₁ : 0 < energy p n (point y) := by
    rw [energy,he',he]
    exact mass_pos A.length h₀ hα H
  refine ⟨y,hy',A.persist hd hn h₀ he₁ hi ?_ ?_⟩
  · exact hs' _ y.property y.val.property.1
  rw [he']
  exact (hc.add (hs₁ hu' hm).symm).enlarge (by linarith)

end FoldExit.SmoothInput
