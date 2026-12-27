module

public import Solution.Analytic.AnalyticComparison

@[expose] public section

/-! # Common thresholds for Proposition 2.5 -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}

def finiteCorrection (_h : Setup ip B m E b θ I) :=
  ∀ f : ℕ → Input → Exit, (∀ n, ∀ x ∈ ball p B, selected ip B m n x (f n x)) →
    ∀ E' ∈ Ioc 0 E, expansion p B m standardAiry f E' →
    ∃ a > (0:ℝ), ∀ r ≤ min B.r a, ∀ δ ≤ min B.δ a, Upper.thirdRate p ⟨B.b,B.ρ,r,δ⟩ f

lemma common_cutoff (H : Upper.Context h) (hx : ¬analyticZero p)
    (hc : ∀ i, I.idx = some i → finiteCorrection h) :
    ∃ E' ∈ Ioc 0 E, ∃ a > (0:ℝ), ∀ r ≤ min B.r a, ∀ δ ≤ min B.δ a,
      comparison p ⟨B.b,B.ρ,r,δ⟩ E' := by
  cases hi : I.idx with
  | some i => exact H.from_selected hi (hc i hi)
  | none =>
    obtain ⟨E',he,f,hf⟩ := H.affine hi
    refine ⟨E',he,b,h.near.pos,?_⟩
    intro r hr δ hd
    obtain ⟨hs,hp⟩ := hf r hr δ hd
    exact hs.affine hp (H.idx.trans hi) H.reg fun hy => (hx hy).elim

theorem comparison_of_correction (ha : admissible p)
    (hc : ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
      (h : Setup ip B m E b θ I), Upper.Context h → ∀ i, I.idx = some i → finiteCorrection h) :
    small p (comparison p) := by
  by_cases hx : analyticZero p
  · exact Analytic.analytic_comparison ha hx
  obtain ⟨l,hl,hu⟩ := Upper.contexts ha
  refine ⟨l,hl,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hb',r,hr,δ,hd,E,he,hf⟩ := hu b hb ρ hρ
  obtain ⟨ip,m,c,θ,I,H,⟨F⟩⟩ := hf r ⟨hr,le_rfl⟩ δ ⟨hd,le_rfl⟩
  obtain ⟨E',he',a,ha',hv⟩ := common_cutoff F hx (hc H F)
  exact ⟨hs,hb',min r a,lt_min hr ha',min δ a,lt_min hd ha',E',
    ⟨he'.1,he'.2.trans_lt he.2⟩,fun r hr δ hd => hv r hr.2 δ hd.2⟩

end FoldExit.Correction
