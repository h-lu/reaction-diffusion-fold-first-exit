module

public import Solution.Restart.CommonArrival

@[expose] public section

/-! # Uniform force comparison of full solutions at equal mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}

def Force (p : Model) (ε L : ℝ) (q r : Run) (s : ℝ) :=
  ∀ t ∈ Icc s q.t, ∀ u ∈ Icc s r.t, mean q t = mean r u →
    SourcePair p 0 ε 0 (q.u t) (q.v t) (r.u u) (r.v u) L

lemma force_exists (J : Upper.Context h) :
    ∃ L ≥ (1:ℝ), μ p 1/4 ≤ L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {x y s},
      x ∈ ball p B → y ∈ ball p B → ε ∈ Ioo 0 E → θ/ε ≤ s →
      Force p ε L (m.run 0 ε y) (m.run 0 ε x) s := by
  obtain ⟨B₀⟩ := bounds_exists J ⟨h.width.pos,h.width.one⟩
  let H := B₀.op
  let K := B₀.K
  let L := max (max 1 (μ p 1/4)) (max (μ p 1/8*K+μ p 1/8+H.Fbound*K) H.Gbound)
  have hp := mu_pos ip.rp.fc.fb.hL one_pos
  have h₀ : 0 < μ p 1/8 := by positivity
  have ha : Tendsto (fun e => 3*H.Fbound*B₀.Y*K*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (3*H.Fbound*B₀.Y*K)
  have hL : 1 ≤ L := le_max_of_le_left (le_max_left _ _)
  refine ⟨L,hL,le_max_of_le_left (le_max_right _ _),?_⟩
  filter_upwards [B₀.eventually,ha.eventually_lt_const h₀] with ε he hh x y s hx hy hε hs t ht u hu hq
  have hv {x : Input} (hx : x ∈ ball p B) {t : ℝ} (ht : t ∈ Icc s (m.run 0 ε x).t) :
      Visit h θ ε (m.run 0 ε x) t :=
    ⟨⟨_,hx,rfl⟩,hε,⟨(div_pos h.width.pos hε.1).le.trans (hs.trans ht.1),ht.2⟩,
      (div_le_iff₀' hε.1).mp (hs.trans ht.1)⟩
  exact source_pair (M:=0) ((hv hy ht).geometry he) ((hv hx hu).geometry he) hq H B₀.surface
    hh.le le_rfl (by simp) (by simp) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) (zero_le_one.trans hL)

structure Twin (p : Model) (B : Box) (ε δ Y L : ℝ) (q r : Run) (s : ℝ) : Prop where
  left : Arc p B 0 ε q s δ Y
  right : Arc p B 0 ε r s δ Y
  one : 1 ≤ L
  coeff : μ p 1/4 ≤ L
  force : Force p ε L q r s
  unit : η ε ≤ 1

end FoldExit.Restart
