module

public import Solution.Probe.CommonRank

@[expose] public section

/-! # Strong bounds at each positive time on the scale used for the time comparison -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

structure Ready (h : Setup ip B m E b θ I) (d : ℕ) (x : Input) (ys : ℕ → Input)
    (N : ℕ → ℕ) (e g : ℕ → ℝ) : Prop where
  idx : I.idx = some d
  freq : Tendsto N atTop atTop
  eps : Tendsto e atTop (𝓝[>] 0)
  pos : ∀ᶠ i in atTop, 0 < g i
  live : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (θ/e i)
  equal : ∀ᶠ i in atTop, data p (N i) (ys i) = data p (N i) x
  scale : ∃ C > (0:ℝ), ∀ᶠ i in atTop, resolution p (N i) d (e i) ≤ C*g i

lemma Ready.truncate (P : Ready h d x ys N e g) (ht : t ∈ Ioc 0 θ) :
    ∀ᶠ i in atTop, Motion h x (ys i) (e i) (t/e i) := by
  filter_upwards [P.live] with i hi
  exact ⟨hi.base,hi.perturbed,hi.localBase,hi.localPerturbed,hi.param,hi.small,hi.unit,
    (div_pos ht.1 hi.param.1).le,(mul_div_cancel₀ _ hi.param.1.ne').trans_le ht.2⟩

lemma Ready.gap (P : Ready h d x ys N e g) (hs : s ∈ Ioc 0 θ) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, atDistance p k (reference m x e i) (perturbed m ys e i)
      (s/e i) (C*g i) := by
  obtain ⟨M,hM,hm⟩ := rank_gap h P.idx hs k
  obtain ⟨C,hC,hc⟩ := P.scale
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [P.live,P.equal,hc,P.freq.eventually (large_eventually ip.rp.fc.fb.hL)]
    with i hi he hr hn
  exact (hm hn hi he).mono ((mul_le_mul_of_nonneg_left hr hM.le).trans_eq (mul_assoc _ _ _).symm)

abbrev snapshot (m : Family) (x : Input) (ys : ℕ → Input) (e g : ℕ → ℝ) (s : ℝ) :=
  RegularArc.regV m x e g 0 (perturbed m ys e) s

lemma Ready.strong (P : Ready h d x ys N e g) (hs : s ∈ Ioc 0 θ)
    (hv : Tendsto (fun i => lower p k (snapshot m x ys e g s i)) atTop (𝓝 (lower p k v))) :
    Tendsto (snapshot m x ys e g s) atTop (𝓝 v) := by
  obtain ⟨C,hC,hb⟩ := P.gap hs k
  refine Packets.recover_strong hC ?_ hv
  filter_upwards [hb,P.pos] with i hi hg
  have hu := sob_smul hi.slow (g i)⁻¹
  rw [abs_of_pos (inv_pos.mpr hg),mul_left_comm,inv_mul_cancel₀ hg.ne',mul_one] at hu
  simpa only [snapshot,RegularArc.regV,normV,vx,Pi.zero_apply,add_zero] using hu

end FoldExit.Probe
