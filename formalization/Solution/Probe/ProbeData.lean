module

public import Solution.Probe.ProbeScale

@[expose] public section

/-! # Common entrance neighborhood for finite data and their two-mode perturbations -/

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
  {J : Upper.Context h} {r : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

abbrev waves (p : Model) (fast : Bool) (x : Input) (j : ℕ) (α : ℝ) (n : ℕ) :=
  addPair p fast p.h n j α x

structure Base (h : Setup ip B m E b θ I) (x : Input) (j : ℕ) (α : ℝ) (fast : Bool) : Prop where
  index : 0 < j
  pos : 0 < α
  regular : SmoothInput.regularData p x
  member : x ∈ ball p B
  localBase : tiny p B.b b x
  room : ∀ᶠ n in atTop, waves p fast x j α n ∈ ball p B ∧
    tiny p B.b b (waves p fast x j α n)

lemma finite_regular (hh : 1 ≤ p.h) (hx : finiteInput x) : SmoothInput.regularData p x := by
  have hu : finiteInput (x.2,x.1) := by
    obtain ⟨k,hk⟩ := hx
    exact ⟨k,fun i hi => (hk i hi).symm⟩
  exact ⟨SmoothInput.smooth_down hh (SmoothInput.finite_smooth _ hu),
    SmoothInput.smooth_down hh (SmoothInput.finite_smooth _ hx)⟩

lemma base_eventually (h : Setup ip B m E b θ I) (hr : a ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (hj : 0 < j) (hx : interiorData p ⟨B.b,B.ρ,a,δ⟩ x) (hf : finiteInput x) (fast : Bool) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), Base h x j α fast := by
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp hx.near
  have ht : 0 < r/(2*Real.sqrt (4^p.h)) := by positivity
  have hm := Upper.subdata hr hd hx.mem
  filter_upwards [Ioo_mem_nhdsGT ht] with α ha
  refine ⟨hj,ha.1,finite_regular h.hh hf,hm.1,hm.2,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  have hp := hj.trans_le hn
  have hy := (nearby_pair (x:=x) (fast:=fast) h.hh hp hn ha.1
    ((lt_div_iff₀' (by positivity)).mp ha.2)).1
  exact Upper.subdata hr hd (hb hy ((pair_mean hp).trans hx.1)).mem

lemma Base.live (P : Base h x j α fast) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (ht : t ∈ Ioc 0 θ) :
    ∀ᶠ i in atTop, Perturbation h x (waves p fast x j α (N i)) (e i) (t/e i) fast p.h (N i) j α := by
  filter_upwards [hn.eventually P.room,hn.eventually (large_eventually ip.rp.fc.fb.hL),
    he.eventually (Ioo_mem_nhdsGT h.H.hE),he.eventually (Ioo_mem_nhdsGT h.W.pos),
    he.eventually (Ioo_mem_nhdsGT one_pos)] with i hi hN h₁ h₂ h₃
  exact ⟨⟨P.member,hi.1,P.localBase,hi.2,h₁,h₂.2,h₃.2.le,(div_pos ht.1 h₁.1).le,
    (mul_div_cancel₀ _ h₁.1.ne').trans_le ht.2⟩,rfl,hN,P.pos.le⟩

end FoldExit.Probe
