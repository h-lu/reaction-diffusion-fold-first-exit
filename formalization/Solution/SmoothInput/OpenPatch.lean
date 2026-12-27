module

public import Solution.SmoothInput.ProfileStability

@[expose] public section

/-! # Open sets within the entrance ball where the endpoint distinction persists -/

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
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}

structure Patch (hl : 0 < p.L) (B : Box) (m : Family) (a δ : ℝ) (U : Set X) : Prop where
  area : IsOpen U
  seed : ∃ v ∈ U, avg v = B.b ∧ finiteInput (flat a,v)
  inside : contained p B a U
  margin : ∃ d > (0:ℝ), ∀ v ∈ U, avg v = B.b → ∀ w : X, avg w = 0 → ‖w‖ < d →
    (flat a,v+w) ∈ ball p B
  near : ∀ v ∈ U, avg v = B.b → ‖v-flat B.b‖ < δ ∧ separated hl B m a v

lemma patch_exists (ha : admissible p) (hp : p.H = 0) (J : Upper.Context h)
    (hr : B.δ < W.radius) (hne : a ≠ center p B.b)
    (ha' : |a-center p B.b| < B.r) (hd : 0 < δ) :
    ∃ U, Patch ha.1 B m a δ U := by
  obtain ⟨v,hf,hv,hδ,hs⟩ := separated_seed ha hp J hr hne ha' hd
  obtain ⟨d,hd₁,hd₂⟩ := exists_between hv.2.2
  have hc : Continuous (fun u => ‖u-flat B.b‖) := by fun_prop
  have hu : ∀ᶠ u in 𝓝 v, ‖u-flat B.b‖ < d ∧ ‖u-flat B.b‖ < δ ∧
      ((flat a,u) ∈ ball p B → separated ha.1 B m a u) :=
    (hc.continuousAt.eventually (gt_mem_nhds hd₁)).and
      ((hc.continuousAt.eventually (gt_mem_nhds hδ)).and (hs.near h hr hv.mem))
  obtain ⟨U,hU,ho,hv'⟩ := mem_nhds_iff.mp hu
  have hi : contained p B a U := fun u hu hm =>
    ⟨hm,hv.2.1.le,((hU hu).1.trans hd₂).le⟩
  refine ⟨U,ho,⟨v,hv',hv.1,hf⟩,hi,⟨B.δ-d,sub_pos.mpr hd₂,?_⟩,?_⟩
  · intro u hu hm w hw hsmall
    refine ⟨?_,hv.2.1.le,?_⟩
    · change avg u+avg w = B.b
      rw [hm,hw,add_zero]
    change ‖u+w-flat B.b‖ ≤ B.δ
    rw [show u+w-flat B.b = (u-flat B.b)+w by abel]
    exact (norm_add_le _ _).trans (by linarith only [(hU hu).1,hsmall])
  exact fun u hu hm => ⟨(hU hu).2.1,(hU hu).2.2 (hi u hu hm)⟩

lemma wave_avg (p : Model) (H : ℕ) (hn : 0 < n) (α : ℝ) :
    avg (wave p H n 1 α) = 0 := low_zero hn

lemma Patch.boosted (q : Patch hl B m a δ U) (hH : p.h < H) :
    ∀ᶠ n in atTop, ∀ v ∈ U, avg v = B.b → (flat a,v+wave p H n 1 1) ∈ ball p B := by
  obtain ⟨d,hd,hb⟩ := q.margin
  have ht := (wave_small hl hH zero_le_one 1).norm
  rw [norm_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with n hn hm v hv hh
  exact hb _ hv hh _ (wave_avg p H hn _) hm

end FoldExit.SmoothInput
