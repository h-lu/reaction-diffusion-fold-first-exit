module

public import Solution.Inner.ContactLaplacian
public import Solution.Inner.PassageBox

public section

/-! # Uniform neighborhoods for the scalar and diffusive estimates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

open FoldExit.AiryAsymp

theorem passage_box (ha : admissible p) :
    ∃ ip : IncomingParams p, ∃ _ : OperatorWindow ip, ∃ _ : SpatialWindow ip,
      airyOK standardAiry ∧ small p fun B E => ∃ m, Nonempty (PassageBox ip B m E) := by
  obtain ⟨ip,⟨A⟩,⟨H⟩,hu⟩ := spatial_window ha
  exact ⟨ip,A,H,standardAiry_ok,passage_box_at ha ip hu⟩

end FoldExit.Inner
