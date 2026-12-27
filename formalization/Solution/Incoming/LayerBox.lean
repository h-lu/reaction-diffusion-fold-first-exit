module

public import Solution.Incoming.LayerApplication
public import Solution.Incoming.FinitePart

@[expose] public section

/-! # A single family for all smaller independent input balls

Select the family at the largest available radii. Restricting its
domain of validity does not change either the reduced or the physical
trajectory, or the event used for stopping.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ E : ℝ} {m : Family}

lemma IncomingBox.restrict (h : IncomingBox ip B m E D S J q₀)
    {r δ E' : ℝ} (hr : r ≤ B.r) (hδ : δ ≤ B.δ) (he : E' ∈ Ioc 0 E) :
    IncomingBox ip ⟨B.b,B.ρ,r,δ⟩ m E' D S J q₀ := by
  obtain ⟨d,hd,hred⟩ := h.reducedData
  refine ⟨he.1,h.hb,h.hρ,h.hq,h.graph,h.red,h.charts,⟨d,hδ.trans_lt hd,hred⟩,?_⟩
  intro n x hx e he'
  have hx' : x ∈ ball p B := ⟨hx.1,hx.2.1.trans hr,hx.2.2.trans hδ⟩
  have a := h.entry n x hx' e ⟨he'.1,he'.2.trans_le he.2⟩
  have b := a.stopped
  exact ⟨a.hb,a.hρ,a.hq,a.he,a.hW,
    ⟨b.pos,b.time,b.prior,b.term,b.extend,b.half,b.fluct⟩,a.red,a.tube,a.init⟩

/-- Constants fixed at a pair of levels. The fields carry only facts
already established for every permitted incoming window. -/
structure LayerBox (ip : IncomingParams p) (B : Box) (m : Family) (E : ℝ) where
  D : LagBall ip
  S : StripData ip D B.b
  J : LagRates
  q₀ : ℝ
  δ : ℝ
  γ : ℝ
  L : ℝ
  damping : ScalarDamping p (center p B.b) B.b δ γ L
  window : IncomingBox ip B m E D S J q₀
  scale : LayerScale S J B.ρ δ
  fast : B.r ≤ scale.d
  slow : B.δ ≤ scale.d
  cutoff : E ≤ scale.d

theorem incoming_layer (ip : IncomingParams p) (ha : admissible p) :
    small p fun B E => ∃ m, Nonempty (LayerBox ip B m E) ∧
      tracking p B m E ∧
      ∀ n, ∀ x ∈ ball p B, ∃ pStar, finitePart p n (m.graph n) (contact p n m x) x pStar := by
  obtain ⟨l,hl,h⟩ := incoming_tracking ip ha
  refine ⟨min l ip.R_inc,lt_min hl ip.hR_inc_pos,?_⟩
  intro b hb ρ hρ
  obtain ⟨hroots,hcenter,r,hr,δ,hδ,E,hE,hw⟩ :=
    h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩ ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨m,D,S,J,q₀,hbox,_⟩ := hw r ⟨hr,le_rfl⟩ δ ⟨hδ,le_rfl⟩
  obtain ⟨d,γ,L,hs⟩ := scalar_damping ip.rp (b := b) hbox.hb
  obtain ⟨A⟩ := layer_scale S J ρ hbox.hb (hb.2.trans_le (min_le_right _ _)) hs.radius
  refine ⟨hroots,hcenter,min r A.d,lt_min hr A.hd,min δ A.d,lt_min hδ A.hd,
    min E A.d,⟨lt_min hE.1 A.hd,(min_le_left _ _).trans_lt hE.2⟩,?_⟩
  intro r' hr' δ' hδ'
  have h' := hbox.restrict (r := r') (δ := δ') (hr'.2.trans (min_le_left _ _))
    (hδ'.2.trans (min_le_left _ _)) (show min E A.d ∈ Ioc 0 E from
      ⟨lt_min hE.1 A.hd,min_le_left _ _⟩)
  exact ⟨m,⟨⟨D,S,J,q₀,d,γ,L,hs,h',A,hr'.2.trans (min_le_right _ _),
    hδ'.2.trans (min_le_right _ _),min_le_right _ _⟩⟩,h'.tracking,
    fun n _ hx => h'.finite_part n hx⟩

end FoldExit.Incoming
