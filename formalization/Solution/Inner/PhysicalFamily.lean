module

public import Solution.Inner.FlightFamily

public section

/-! # Physical realization and both tracking statements with the frozen order of choices -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}

variable {m : Family} {E E' : ℝ}

lemma PassageBox.on_subball (P : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (H : SpatialWindow ip) (A : OperatorWindow ip)
    (he : E' ∈ Ioc 0 E) (hc : crossing p B m E')
    {r' δ : ℝ} (hr : r' ≤ B.r) (hδ : δ ≤ B.δ) :
    let B' : Box := ⟨B.b,B.ρ,r',δ⟩
    realizes p B' m E' ∧ tracking p B' m E' ∧ innerWindow p B' m standardAiry E' ∧
      crossing p B' m E' := by
  intro B'
  have hb : ball p B' ⊆ ball p B :=
    fun _ hx => ⟨hx.1,hx.2.1.trans hr,hx.2.2.trans hδ⟩
  have hu := P.layer.window.restrict hr hδ he
  refine ⟨hu.realizes (fun n x hx e h => (hc n x (hb hx) e h).1),hu.tracking,?_,
    fun n x hx e h => hc n x (hb hx) e h⟩
  intro t ht σ hσ
  obtain ⟨C,hC,d,hd,h⟩ := P.inner_window hh H A he.1 t ht σ hσ
  exact ⟨C,hC,d,hd,fun n x hx => h n x (hb hx)⟩

theorem physical_family (ha : admissible p) :
    small p fun B E => ∃ m, realizes p B m E ∧ airyOK standardAiry ∧ tracking p B m E ∧
      innerWindow p B m standardAiry E ∧ crossing p B m E := by
  obtain ⟨ip,A,H,hai,l,hl,h⟩ := passage_box ha
  refine ⟨l,hl,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,hf⟩ := h b hb ρ hρ
  obtain ⟨m,⟨P⟩⟩ := hf r₀ ⟨hr,le_rfl⟩ δ₀ ⟨hδ,le_rfl⟩
  obtain ⟨E',he',hu⟩ := P.crosses ha.2.1 H A
  refine ⟨hs,hc,r₀,hr,δ₀,hδ,E',⟨he'.1,he'.2.trans_lt he.2⟩,?_⟩
  intro r' hr' δ hδ'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := P.on_subball ha.2.1 H A he' hu hr'.2 hδ'.2
  exact ⟨m,h₀,hai,h₁,h₂,h₃⟩

end FoldExit.Inner
