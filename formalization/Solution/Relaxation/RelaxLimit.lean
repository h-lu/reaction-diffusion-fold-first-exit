module

public import Solution.Relaxation.RelaxFlow

public section

/-! # Tracking a continuous family of equilibria at every positive slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}

lemma exp_limit (hd : 0 < δ) (he : Tendsto e atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => Real.exp (-(δ/e i))) atTop (𝓝 0) := by
  have hx := ((tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp he).const_mul_atTop hd
  simpa only [Function.comp_def,div_eq_mul_inv] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)

lemma follows_bound (P : ∀ᶠ i in atTop, Follows p (e i) τ f (seqU i)) :
    ∃ C ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖seqU i t‖ ≤ C := by
  obtain ⟨i,hi⟩ := P.exists
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hi.cont
  have hc := (norm_nonneg _).trans (hC _ (left_mem_Icc.mpr hi.time.le))
  exact ⟨2*C,by positivity,P.mono fun _ hj _ ht => hj.bound hc hC ht⟩

theorem follows_limit (P : ∀ᶠ i in atTop, Follows p (e i) τ f (seqU i))
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (hs : s ∈ Ioc 0 τ)
    (hz : lap p z (-w)) (hf : f s = z+w) :
    Tendsto (fun i => seqU i (s/e i)) atTop (𝓝 z) := by
  obtain ⟨C,hc,hC⟩ := follows_bound P
  obtain ⟨i,hi⟩ := P.exists
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨r,hr,hh⟩ := Metric.continuousWithinAt_iff.mp
    (hi.cont s (Ioc_subset_Icc_self hs)) (δ/4) (by positivity)
  let d := min (r/2) s
  have hd : 0 < d := lt_min (half_pos hr) hs.1
  have hds : d ≤ s := min_le_right _ _
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hl := (exp_limit (half_pos hd) he).mul_const (C+‖z‖)
  rw [zero_mul] at hl
  filter_upwards [P,hC,hl.eventually (gt_mem_nhds (half_pos hδ))] with j hj hb hx
  have hp := hj.pos
  have h₁ := div_nonneg (sub_nonneg.mpr hds) hp.le
  have h₂ := div_le_div_of_nonneg_right (sub_le_self s hd.le) hp.le
  have h₃ := div_le_div_of_nonneg_right hs.2 hp.le
  rw [dist_eq_norm]
  refine (hj.approx hz h₁ ⟨h₂,h₃⟩ (by positivity : 0 ≤ δ/4) ?_).trans_lt ?_
  · intro t ht
    have ht' := scaled_mem hp (show t ∈ Icc 0 (τ/e j) from ⟨h₁.trans ht.1,ht.2.trans h₃⟩)
    have hx₁ := (div_le_iff₀' hp).mp ht.1
    have hx₂ := (le_div_iff₀' hp).mp ht.2
    have hu : dist (e j*t) s < r := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx₂)]
      linarith only [hx₁,hdr]
    rw [← hf,← dist_eq_norm]
    exact (hh ht' hu).le
  · have h₄ := (norm_sub_le _ z).trans (add_le_add_left (hb _ ⟨h₁,h₂.trans h₃⟩) _)
    rw [show -(1/2:ℝ)*(s/e j-(s-d)/e j) = -(d/2/e j) by ring]
    have h₅ := (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le).trans_lt hx
    linarith only [h₅]

end FoldExit.Relaxation
