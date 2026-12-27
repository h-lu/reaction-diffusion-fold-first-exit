module

public import Solution.Match.AccuracyChoice

@[expose] public section

/-! # Pairing with arbitrarily small scaled errors up to the actual exit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}
variable {b₁ d₁ : ℝ}

def pairedAt (ip : IncomingParams p) (B : Box) (m : Family) (x : Input) (ys : ℕ → Input)
    (e g : ℕ → ℝ) (δ Y L ρ c γ : ℝ) (v : X) (i : ℕ) :=
  ∃ T o, Close p B (e i) δ Y L (Shift.perturbed m ys e i) (reference m x e i)
    (last ip m x e δ i) (last ip m x e ρ i) c (g i) γ T o v

theorem pairing (J : Upper.Context h) (hw : B.δ < W.radius)
    (R₁ : Linearized W (down p x.2)) (u : X)
    (P : Seed h x ys τ e g (R₁.path (QCLM u) τ))
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hb : ∀ᶠ i in atTop, Twin p B (e i) δ Y L (Shift.perturbed m ys e i)
      (reference m x e i) (last ip m x e δ i)) (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ ρ ∈ Ioo (0:ℝ) δ, ∀ᶠ i in atTop,
      pairedAt ip B m x ys e g δ Y L ρ (timeD R₁ u) γ (fieldD R₁ u) i := by
  have hl := ip.rp.fc.fb.hL
  have hm := half_pos (mu_pos hl one_pos)
  have hC := one_pos.trans_le (energy_cost hL hY).1
  obtain ⟨ζ,hζ,h₁⟩ := select_burst hm hC hγ.1
  obtain ⟨K,hK,hk⟩ := advance_size hY hζ.1
  obtain ⟨w,z,hwz,hd⟩ := smooth_point p (fieldD R₁ u) (half_pos hK)
  have ha := budget_pos w z
  obtain ⟨ρ,hρ,h₂⟩ := select_phase hm hC ha hγ.1 hδ.1
  refine ⟨ρ,hρ,?_⟩
  obtain ⟨hu,hv⟩ := common_arrival J hw R₁ u P ⟨hρ.1,hρ.2.le.trans hδ.2⟩
  have hs := small_parameters P.fine hγ.1 hρ.1 K ζ
    (persistent (μ p 1/2) (energyCost L Y) (budget w z)) (γ+‖w‖)
  filter_upwards [P.fine.positive,P.fine.pos,room_at J P hw (timeD R₁ u) hρ hb,hs,
    hu.eventually (gt_mem_nhds hK),Metric.tendsto_nhds.mp hv _ (half_pos hK)]
    with i he hg hi hh hf hv'
  rw [dist_eq_norm] at hv'
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ (fieldD R₁ u) _).trans
    ((add_lt_add hv' hd).le.trans_eq (add_halves K))
  have hf' := raw_errors he hg hf.le h₃
  obtain ⟨T,o,h₄⟩ := begin_pair hi hg hk hh.1 hf'.1 hf'.2
  have h₅ := ((half_lt_self hK).le.trans hk.2.2.2).trans hζ.2
  exact ⟨T,o,h₄.close hl hwz (hd.le.trans h₅)
    ⟨hm,hC,ha,hζ.1,he,hg,hγ.2,h₁,h₂⟩ hζ.2 hh.2.1 hh.2.2⟩

end FoldExit.Match
