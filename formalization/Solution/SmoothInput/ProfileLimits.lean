module

public import Solution.SmoothInput.CenteredErrors

public section

/-! # The joint formula and the two iterated limits on the chosen sequence -/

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

variable {A : Airy} {D : ℕ → Input → Exit}

lemma joint_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (hn : ∀ k, 0 < N k)
    (hc : atCorner (fun k => centered hl B m a (N k) v)) :
    joint p B m (flat a,v) N (profile hl B m a v) := by
  have hm := ball_member h.hh hr hv
  refine ⟨derivative B m (down p v),Sampling.signal hl (m.graph 0) a (down p v),
    hm.derivative_spec,?_,fun lam ha => ⟨rfl,?_⟩⟩
  · simp only [avg_flat]
    exact (cooling hl h hv).respond hl
  intro k e hk he hs
  have hd := (corner_iff.mp hc) k e hk he
  have hp : ∀ᶠ i in atTop, 0 < e i * μ p (N (k i)) :=
    (tendsto_nhdsWithin_iff.mp he).2.mono fun i hi => mul_pos hi (mu_pos hl (hn _))
  have hy := fixed_profile hl h hr hv hp hs ha
  simpa only [centered,sub_add_cancel,zero_add] using hd.add hy

theorem iterated_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (hs : separated hl B m a v)
    (hex : expansion p B m A D E') (he : 0 < E') (hn : ∀ k, 0 < N k)
    (ht : Tendsto N atTop atTop) (hc : atCorner (fun k => centered hl B m a (N k) v))
    (hp : ∀ t ∈ Ioo 0 E', ∃ y, Tendsto (fun k => centered hl B m a (N k) v t) atTop (𝓝 y)) :
    iterated p B m (flat a,v) N (profile hl B m a v) E' := by
  have ht₀ := hc.first_parameter
    (D:=fun k => reducedRatio p (N k) B m (down p v)-profile hl B m a v (some 0))
    (fun k => centered_zero hl h hr hv hex he (hn k))
  choose! f hf using hp
  have hlim := hc.first_rank he hf
  refine ⟨fun k => fixed_rank_limit hex he hv _,?_,
    ⟨fun t => f t + profile hl B m a v none,?_,?_⟩,hs.distinctions⟩
  · simpa only [sub_add_cancel,zero_add] using ht₀.add_const (profile hl B m a v (some 0))
  · intro t ht'
    simpa only [centered,sub_add_cancel] using
      (hf t ht').add (fixed_e_profile hl h hr hv ht'.1 ht)
  simpa only [zero_add] using hlim.add_const (profile hl B m a v none)

end FoldExit.SmoothInput
