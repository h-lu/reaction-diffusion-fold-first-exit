module

public import Solution.Incoming.ContactBound
public import Solution.Airy.PoleLimit

public section

/-! # Finite part and Airy pole data on the same solution family -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}

open FoldExit.AiryAsymp FoldExit.AiryPole

theorem LayerBox.pole (H : LayerBox ip B m E)
    (n : ℕ) (hx : x ∈ ball p B) (pStar : X) :
    ∃ C : ℝ, polePart p n (m.graph n) (contact p n m x) standardAiry pStar C := by
  have hr := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  rw [H.window.graph]
  exact polePart_exists (by linarith only [hr.tube.k]) hr.tube.nu hr.red.inner_source

theorem LayerBox.contact_data (H : LayerBox ip B m E) (A : OperatorWindow ip)
    (hh : 1 ≤ p.h) (u : UniformPath ip B.b M) (n : ℕ) (hx : x ∈ ball p B) :
    let z := contact p n m x
    let g := m.graph n
    ∃ y P pStar C, FirstCorrection ip m n x y P pStar ∧
      finitePart p n g z x pStar ∧ polePart p n g z standardAiry pStar C ∧
      ‖pStar‖ ≤ starFactor H A M ∧
      ‖stableValue ip.rp.fc n z‖ ≤ stableCost A M ∧
      |readout p n g z (stableValue ip.rp.fc n z)| ≤ readoutCost A M := by
  intro z g
  obtain ⟨y,P,pStar,h,hf⟩ := H.correction n hx
  obtain ⟨C,hC⟩ := H.pole n hx pStar
  have hr := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have hv := u.terminal hr.red H.window.hb.1
  refine ⟨y,P,pStar,C,h,hf,hC,h.star_size H A hh hx u,hr.red.stable_bound A hv,?_⟩
  unfold g
  rw [H.window.graph]
  exact hr.red.readout_bound A hv

theorem incoming_pole (ha : admissible p) :
    ∃ ip : IncomingParams p, ∃ _ : OperatorWindow ip, airyOK standardAiry ∧
      small p fun B E => ∃ m M, Nonempty (LayerBox ip B m E) ∧ UniformPath ip B.b M ∧
        tracking p B m E ∧ ∀ n, ∀ x ∈ ball p B, ∃ y P pStar C,
        FirstCorrection ip m n x y P pStar ∧ finitePart p n (m.graph n) (contact p n m x) x pStar ∧
        polePart p n (m.graph n) (contact p n m x) standardAiry pStar C := by
  obtain ⟨ip,⟨A⟩,b₀,hb₀,hu⟩ := uniform_path ha
  obtain ⟨l,hl,h⟩ := incoming_layer ip ha
  refine ⟨ip,A,standardAiry_ok,min l b₀,lt_min hl hb₀,?_⟩
  intro b hb ρ hρ
  obtain ⟨M,u⟩ := hu b ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hr,hc,r,h₁,δ,h₂,e,h₃,hw⟩ :=
    h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩ ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  refine ⟨hr,hc,r,h₁,δ,h₂,e,h₃,?_⟩
  intro r' hr' δ' hδ'
  obtain ⟨m,⟨H⟩,ht,_⟩ := hw r' hr' δ' hδ'
  refine ⟨m,M,⟨H⟩,u,ht,?_⟩
  intro n x hx
  obtain ⟨y,P,pStar,C,hf,hp,hc,_⟩ := H.contact_data A ha.2.1 u n hx
  exact ⟨y,P,pStar,C,hf,hp,hc⟩

end FoldExit.Incoming
