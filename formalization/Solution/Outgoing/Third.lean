module

public import Solution.Outgoing.SectionFlow
public import Solution.Outgoing.ExitCoefficients

public section

/-! # Existence of the prescribed bounded-order coefficient independently of the parameter -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact} {B : Box}
    {a b : ℝ} {u v w : X} {o : ℝ → ℝ}
variable {ip : IncomingParams p} {m : Family} {x : Input} {E : ℝ}

open FoldExit.AiryAsymp

theorem third_exists (H : LayerBox ip B m E) (n : ℕ)
    (hh : 1 ≤ p.h) (hx : x ∈ ball p B) :
    let z := contact p n m x
    let g := m.graph n
    ∃ y P pStar C T v u, FirstCorrection ip m n x y P pStar ∧
      finitePart p n g z x pStar ∧ polePart p n g z standardAiry pStar C ∧
      quadratures p n g z B standardAiry pStar C T v ∧ fastCorrection p n g z B v u := by
  intro z g
  obtain ⟨y,P,pStar,C,T,v,h,hf,hp,hq⟩ := coefficient_data H n hh hx
  obtain ⟨hr,hs⟩ := contact_simple H n hh hx
  have hc := H.window.charts n
  have hu : ∃ u, fastCorrection p n g z B v u := by
    unfold g
    rw [H.window.graph] at hc hr hs ⊢
    exact fast_correction hc hr hs v
  obtain ⟨u,hu⟩ := hu
  exact ⟨y,P,pStar,C,T,v,u,h,hf,hp,hq,hu⟩

theorem exit_coefficient (H : LayerBox ip B m E) (hh : 1 ≤ p.h) :
    ∃ b : ℕ → Input → Exit, ∀ n, ∀ x ∈ ball p B,
      third p n (m.graph n) (contact p n m x) B standardAiry x (b n x) := by
  have h (n : ℕ) (x : Input) (hx : x ∈ ball p B) :
      ∃ a, third p n (m.graph n) (contact p n m x) B standardAiry x a := by
    obtain ⟨_,_,pStar,C,T,v,u,_,hf,hp,hq,hu⟩ := third_exists H n hh hx
    exact ⟨(T,v,u),pStar,C,hf,hp,hq,hu⟩
  choose! b hb using h
  exact ⟨b,hb⟩

theorem incoming_third (ha : admissible p) :
    ∃ ip : IncomingParams p, ∃ _ : OperatorWindow ip, airyOK standardAiry ∧
      small p fun B E => ∃ m M, Nonempty (LayerBox ip B m E) ∧ UniformPath ip B.b M ∧
        tracking p B m E ∧ ∃ b : ℕ → Input → Exit, ∀ n, ∀ x ∈ ball p B,
          third p n (m.graph n) (contact p n m x) B standardAiry x (b n x) := by
  obtain ⟨ip,A,ha',l,hl,h⟩ := incoming_pole ha
  refine ⟨ip,A,ha',l,hl,?_⟩
  intro b hb ρ hρ
  obtain ⟨hr,hc,r,h₁,δ,h₂,e,h₃,hw⟩ := h b hb ρ hρ
  refine ⟨hr,hc,r,h₁,δ,h₂,e,h₃,?_⟩
  intro r' hr' δ' hδ'
  obtain ⟨m,M,⟨H⟩,u,ht,_⟩ := hw r' hr' δ' hδ'
  exact ⟨m,M,⟨H⟩,u,ht,exit_coefficient H ha.2.1⟩

end FoldExit.Outgoing
