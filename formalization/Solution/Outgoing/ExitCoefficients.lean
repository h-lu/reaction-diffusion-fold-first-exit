module

public import Solution.Outgoing.FrozenQuadratures
public import Solution.Incoming.ContactData

public section

/-! # The first three defining problems for the bounded-order term -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {g : Chart} {z : Contact} {B : Box} {w : X} {m : Family}
    {ip : IncomingParams p} {E c : ℝ} {x : Input}

open FoldExit.AiryAsymp

lemma contact_simple (H : LayerBox ip B m E) (n : ℕ)
    (hh : 1 ≤ p.h) (hx : x ∈ ball p B) :
    let z := contact p n m x
    let g := m.graph n
    reduced p n g z (down p x.2) ∧ simple p n g z B (μ p 1/2) := by
  obtain ⟨d,hd,h⟩ := H.window.reducedData
  exact h n _ ((avg_down hh x.2).trans hx.1)
    ((down_distance hh x.2 B.b).trans_lt (hx.2.2.trans_lt hd))

theorem coefficient_data (H : LayerBox ip B m E) (n : ℕ)
    (hh : 1 ≤ p.h) (hx : x ∈ ball p B) :
    let z := contact p n m x
    let g := m.graph n
    ∃ y P pStar C T v, FirstCorrection ip m n x y P pStar ∧
      finitePart p n g z x pStar ∧ polePart p n g z standardAiry pStar C ∧
      quadratures p n g z B standardAiry pStar C T v := by
  intro z g
  obtain ⟨y,P,pStar,hy,hf⟩ := H.correction n hx
  obtain ⟨C,hC⟩ := H.pole n hx pStar
  obtain ⟨hr,hs⟩ := contact_simple H n hh hx
  have he := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have hk : 0 < κ p n g z := by
    unfold g z
    rw [H.window.graph]
    linarith only [he.tube.k]
  obtain ⟨T,v,hv⟩ := frozen_integrals ip.rp.fc.fb.hL (H.window.charts n) hr hs hk
    standardAiry pStar C
  exact ⟨y,P,pStar,C,T,v,hy,hf,hC,hv⟩

end FoldExit.Outgoing
