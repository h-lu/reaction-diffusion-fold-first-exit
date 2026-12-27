module

public import Solution.Inner.ContinueCut

public section

/-! # A common observation interval reaching the outgoing matching point -/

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

theorem PassageBox.arrival {m : Family} {E : ℝ} (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y Q w,
      FirstCorrection ip m n x y Q w →
      Arrival P.layer.S P.layer.J P.layer.q₀ n e x (contact p n m x) (m.run n e x)
        H A (unitOf e) P.M w K C := by
  obtain ⟨K,hk,hf⟩ := P.comparison hh H A
  obtain ⟨C,hc,hp⟩ := pole_control K
  refine ⟨K,hk,C,hc,?_⟩
  filter_upwards [P.window hh H A,hf,pole_range K C,full_length radius,
    small_power 1 (by decide : 0 < 15) (half_pos P.layer.window.hρ)]
    with e hw hb hl hr hρ n x hx y Q w H₀
  rw [one_mul] at hρ
  have h := hw n x hx
  let z := contact p n m x
  let q := ScalarData.ofContact ip.rp.fc n z w
  obtain ⟨hu,ht⟩ := hb n x hx y Q w H₀
  have hp₀ := hp q hu
  have h₁ := h.continue_cut hr hρ hu hl hp₀ ht
  obtain ⟨h₂,h₃⟩ := poleCut_bounds hu h.powers hr
  have ho : allowed z (m.run n e x) e (unitOf e) (poleCut q (unitOf e)) :=
    ⟨abs_le.mpr ⟨by linarith only [h₂,hl.long],h₃⟩,h₁.le⟩
  exact ⟨h,hl,hp₀,h₁,ho,ht _ ho le_rfl⟩

end FoldExit.Inner
