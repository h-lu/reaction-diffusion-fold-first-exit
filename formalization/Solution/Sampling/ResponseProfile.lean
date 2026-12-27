module

public import Solution.Sampling.TwoComponents

@[expose] public section

/-! # The reduced profile and its endpoint difference -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}
variable {ws : ι → X} {τ : ι → ℝ}

def profile (hl : 0 < p.L) (B : Box) (m : Family) (a : ℝ) (v : X) (lam : Option ℝ) : Exit :=
  derivative B m (down p v) (signal hl (m.graph 0) a (down p v) lam)

def separated (hl : 0 < p.L) (B : Box) (m : Family) (a : ℝ) (v : X) : Prop :=
  distinct 1 (derivative B m (down p v) (contrast hl (m.graph 0) a (down p v)))

lemma separated.distinctions {hl : 0 < p.L} (h : separated hl B m a v) :
    (profile hl B m a v (some 0)).1 ≠ (profile hl B m a v none).1 ∧
    coef p (profile hl B m a v (some 0)).2.1 1 ≠ coef p (profile hl B m a v none).2.1 1 := by
  unfold separated contrast at h
  rw [map_sub] at h
  unfold profile signal
  simp only [sample,ite_true]
  refine ⟨sub_ne_zero.mp h.1,?_⟩
  rw [coef,coef,ne_eq,div_left_inj₀ (Real.sqrt_pos.mpr (q_pos p 1)).ne']
  exact sub_ne_zero.mp h.2

lemma down_limit (hh : 1 ≤ p.h) (hw : Tendsto ws l (𝓝 v)) :
    Tendsto (fun i => down p (ws i)) l (𝓝 (down p v)) := by
  simp only [← downCLM_eq_down hh]
  exact ((downCLM p hh).continuous.tendsto _).comp hw

lemma separated.near {hl : 0 < p.L} (h : separated hl B m a v)
    (H : Setup ip B m E b θ I) (hr : B.δ < W.radius) (hv : (flat a,v) ∈ ball p B) :
    ∀ᶠ u in 𝓝 v, (flat a,u) ∈ ball p B → separated hl B m a u := by
  apply (eventually_nhdsWithin_iff (s:={u : X | (flat a,u) ∈ ball p B})).mp
  let f := fun u : X => (flat a,u)
  let L := 𝓝[{u : X | (flat a,u) ∈ ball p B}] v
  have ht : Tendsto id L (𝓝 v) := nhdsWithin_le_nhds
  have hc := contrast_continuous hl a (lower_at_input H hv)
  have hd : Tendsto f L (𝓝 (flat a,v)) := tendsto_const_nhds.prodMk_nhds ht
  have he : ∀ᶠ u in L, f u ∈ ball p B := self_mem_nhdsWithin
  exact distinct_persists h (ball_response_eventually H hr he hv hd
    (hc.tendsto.comp (down_limit H.hh ht)))

lemma profile_limit (hl : 0 < p.L) (H : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    {uₙ : ℕ → X} {rₙ : ℕ → ℝ} (hv : (flat a,v) ∈ ball p B)
    (hi : ∀ᶠ i in atTop, (flat a,uₙ i) ∈ ball p B) (hw : Tendsto uₙ atTop (𝓝 v))
    (ht : ∀ᶠ i in atTop, 0 < rₙ i) (hs : approaches rₙ lam) (ha : allowed lam) :
    Tendsto (fun i => profile hl B m a (uₙ i) (some (rₙ i))) atTop
      (𝓝 (profile hl B m a v lam)) := by
  have hc := (cooling hl H hv).signal_limit hl (hi.mono fun _ hi' => cooling hl H hi')
    (down_limit H.hh hw) H.H.hb.1 ht hs ha
  exact ball_response_eventually H hr (x:=fun i => (flat a,uₙ i)) hi hv
    (tendsto_const_nhds.prodMk_nhds hw) hc

end FoldExit.Sampling
