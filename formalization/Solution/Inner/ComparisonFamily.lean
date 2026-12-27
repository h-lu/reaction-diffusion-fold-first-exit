module

public import Solution.Inner.Observed

public section

/-! # One comparison constant and cutoff work for the whole entrance ball -/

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

theorem PassageBox.comparison {m : Family} {E : ℝ} (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ K ≥ (1:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y Q w,
      FirstCorrection ip m n x y Q w →
      let z := contact p n m x
      let j := buildChart ip.rp.fc n
      let r := m.run n e x
      let a := unitOf e
      let q := ScalarData.ofContact ip.rp.fc n z w
      q.bounded K ∧ ∀ t, allowed z r e a t → t ≤ q.pole-a^16 →
        Comparison q e a K t (scaledMean j z r e) (fieldError p n j z w r e) := by
  let L := P.layer
  obtain ⟨U,hU⟩ := surface_bounds ip.rp.fc
  obtain ⟨R,hR⟩ := graph_remainder ip
  obtain ⟨D,_,hd⟩ := field_overlap L A hh P.path
  obtain ⟨T,h₁,h₂,h₃⟩ := heat_constant L.J A B.b P.M (starModulus L A P.M)
  obtain ⟨K,hk,hc⟩ := ((eventually_ge_atTop 1).and (uniform_costs L.S L.J B.ρ P.M H A
    P.C (starFactor L A P.M) D U R T)).exists
  refine ⟨K,hk,?_⟩
  filter_upwards [hd,P.window hh H A,small_heat_window L.window.hb.1]
    with e he hw hs n x hx y Q w h z j r a q
  have ho := hw n x hx
  have hv := h.star_size L A hh hx P.path
  refine ⟨ho.band P.speed hv hc.speed hc.velocity hc.slope hc.star hc.stable,?_⟩
  intro t ht ht'
  have hm := (he n x hx y Q w h).2
  rw [L.window.graph] at hm
  exact ho.comparison P.speed hU hR hc hv ht
    (ho.heat_bounds hs (fun _ hd' => h.star_heat L A hh hx P.path hd') h₁ h₂ h₃) hm ht'

end FoldExit.Inner
