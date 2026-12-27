module

public import Solution.LocalFlow.UniformPair

@[expose] public section

/-! # A slow-time window independent of both ranks and input radii -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}

variable {P : ℝ × ℝ → Prop}

def pairsOn (p : Model) (B : Box) (m : Family) (E d R C A α : ℝ) (P : ℝ × ℝ → Prop) :=
  ∀ n, ∀ x ∈ ball p B, tiny p B.b d x → ∀ n', ∀ x' ∈ ball p B, tiny p B.b d x' →
    ∀ e ∈ Ioo 0 E, e < d → ∀ t, 0 ≤ t → e*t ≤ d →
      LocalPair p B.b R C A e t α P (m.run n e x) (m.run n' e x')

theorem pair_interval (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hh : 1 ≤ p.h) (hs : smoothBounds p B m E (p.h-1))
    (hr : 0 ≤ B.r) (hd : 0 ≤ B.δ) (hb : B.b < ip.R_inc)
    (hP : ∀ᶠ z in 𝓝 (Entry.point p B.b), P z) (hα : 0 < α) :
    ∃ A ≥ ip.R_inc, ∃ d > (0:ℝ), d ≤ B.b/4 ∧
      pairsOn p B m E d R ip.R_inc A α P := by
  have hL := ip.rp.fc.fb.hL
  have h₀ := center_range H hR hh hr hd
  obtain ⟨A,ha,hf⟩ := profiles H hR heR hs
  obtain ⟨δ,hδ,hc⟩ := center_average hL (hR.fast.partial (1,0,0)) h₀ (p.h-1) hα
  obtain ⟨β,hβ,hg⟩ := scalar_radius hL hP
  obtain ⟨d,h₁,h₂,ht⟩ := common_time H hh hs hb (lt_min hδ hβ)
  refine ⟨A,ha,min d δ,lt_min h₁ hδ,(min_le_left _ _).trans h₂,?_⟩
  intro n x hx hx₁ n' x' hx' hx₁' e he he' t h₃ h₄
  have he₁ := he'.trans_le (min_le_left _ _)
  have ht' := h₄.trans (min_le_left _ _)
  have hlo {x : Input} (h : tiny p B.b (min d δ) x) : tiny p B.b d x :=
    ⟨h.1.trans (min_le_left _ _),h.2.trans (min_le_left _ _)⟩
  obtain ⟨h₅,hw⟩ := ht n x hx (hlo hx₁) e he he₁ t h₃ ht'
  obtain ⟨h₆,hw'⟩ := ht n' x' hx' (hlo hx₁') e he he₁ t h₃ ht'
  have hle := le_min h₅ h₆
  have hdata := profile_pair (hf n x hx e he) (hf n' x' hx' e he) ⟨h₃,hle⟩
  refine ⟨hle,hdata,hg (near_mono hw (min_le_right _ _)) (near_mono hw' (min_le_right _ _)),?_⟩
  rw [dissipation,neg_neg]
  exact hc hdata.start hdata.finish (by rw [abs_of_pos he.1]; exact he'.le.trans (min_le_right _ _))
    (near_mono hw (min_le_left _ _)) (near_mono hw' (min_le_left _ _))

lemma pair_restrict (H : pairsOn p B m E d R C A α P) {ρ σ E' : ℝ}
    (hr : ρ ≤ min B.r d) (hs : σ ≤ min B.δ d) (he : E' ≤ min E d)
    (n : ℕ) (hx : x ∈ ball p ⟨B.b,B.ρ,ρ,σ⟩) (he' : e ∈ Ioo 0 E')
    (ht : 0 ≤ t) (hθ : e*t ≤ d) :
    LocalPair p B.b R C A e t α P (m.run n e x) (m.run 0 e x) := by
  obtain ⟨hf,hf'⟩ := le_min_iff.mp (hx.2.1.trans hr)
  obtain ⟨hg,hg'⟩ := le_min_iff.mp (hx.2.2.trans hs)
  have h : x ∈ ball p B := ⟨hx.1,hf,hg⟩
  have h' : tiny p B.b d x := ⟨hf',hg'⟩
  exact H n x h h' 0 x h h' e ⟨he'.1,he'.2.trans_le (he.trans (min_le_left _ _))⟩
    (he'.2.trans_le (he.trans (min_le_right _ _))) t ht hθ

end FoldExit.LocalFlow
