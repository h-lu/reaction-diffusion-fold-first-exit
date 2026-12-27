module

public import Solution.Inner.ContactLocation
public import Solution.Incoming.ContactData

@[expose] public section

/-! # A common family with room for continuation beyond the reduced hit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ}
    {E C M : ℝ} {x : Input} {z : Contact} {v w : X}

open FoldExit.AiryAsymp

structure PassageBox (ip : IncomingParams p) (B : Box) (m : Family) (E : ℝ) where
  layer : LayerBox ip B m E
  M : ℝ
  path : UniformPath ip B.b M
  C : ℝ
  speed : VelocityBounds ip.rp.fc C
  level : smallSection C B.ρ
  margin : ∀ n, ∀ x ∈ ball p B, (contact p n m x).T ≤ 9*B.b/8

lemma gap_radius (H : LayerBox ip B m E) (hh : 1 ≤ p.h) :
    ∃ d > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ‖x.2 - flat B.b‖ < d →
      (contact p n m x).T ≤ 9*B.b/8 := by
  let B₀ : Box := ⟨B.b,B.ρ,0,0⟩
  have hc := H.window.charts
  rw [H.window.graph] at hc
  have hσ : 0 < B.b/(8*(1+2*ip.rp.fc.fb.C_z)) := by
    have := H.window.hb.1
    have := ip.rp.fc.fb.hC_z_pos
    positivity
  obtain ⟨d,hd,_,hf⟩ := small_reduced_fluct ip.rp (B := B₀) H.window.hb
    H.window.hρ (hc 0).1 hσ
  refine ⟨d,hd,?_⟩
  intro n x hx hdx
  have havg := (avg_down hh x.2).trans hx.1
  have he := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  refine time_gap (ip := ip) (hc n) he.red.red havg ?_
  have ht := right_mem_Icc.mpr he.red.red.1.le
  unfold contact at ht ⊢
  rw [H.window.red] at ht ⊢
  exact (hf n _ havg ((down_distance hh x.2 B.b).trans_lt hdx) _ ht).le

theorem passage_box_at (ha : admissible p) (ip : IncomingParams p)
    (hu : ∃ b₀ > (0:ℝ), ∀ b ∈ Ioo 0 b₀, ∃ M, UniformPath ip b M) :
    small p fun B E => ∃ m, Nonempty (PassageBox ip B m E) := by
  obtain ⟨b₀,hb₀,hu⟩ := hu
  obtain ⟨l,hl,h⟩ := incoming_layer ip ha
  obtain ⟨C,hC⟩ := velocity_bounds ip.rp.fc
  obtain ⟨d,hd,hs⟩ := section_level hC
  refine ⟨min l (min d b₀),lt_min hl (lt_min hd hb₀),?_⟩
  intro b hb ρ hρ
  obtain ⟨M,u⟩ := hu b ⟨hb.1,hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hr,hc,r,h₁,δ,h₂,e,h₃,hw⟩ :=
    h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩ ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨m,⟨H⟩,_⟩ := hw r ⟨h₁,le_rfl⟩ δ ⟨h₂,le_rfl⟩
  obtain ⟨D,hD,hg⟩ := gap_radius H ha.2.1
  refine ⟨hr,hc,r,h₁,min δ (D/2),lt_min h₂ (half_pos hD),e,h₃,?_⟩
  intro r' hr' δ' hδ'
  have hδ := hδ'.2.trans (min_le_left _ _)
  have hu := H.window.restrict hr'.2 hδ ⟨H.window.hE,le_rfl⟩
  let H' : LayerBox ip ⟨b,ρ,r',δ'⟩ m e :=
    ⟨H.D,H.S,H.J,H.q₀,H.δ,H.γ,H.L,H.damping,hu,H.scale,hr'.2.trans H.fast,
      hδ.trans H.slow,H.cutoff⟩
  refine ⟨m,⟨⟨H',M,u,C,hC,hs _ ⟨hρ.1,hρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,?_⟩⟩⟩
  intro n x hx
  exact hg n x ⟨hx.1,hx.2.1.trans hr'.2,hx.2.2.trans hδ⟩
    (hx.2.2.trans_lt ((hδ'.2.trans (min_le_right _ _)).trans_lt (half_lt_self hD)))

end FoldExit.Inner
