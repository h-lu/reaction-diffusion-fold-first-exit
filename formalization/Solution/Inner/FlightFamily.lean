module

public import Solution.Inner.PhysicalHit

@[expose] public section

/-! # Uniform flight through the first section for each admissible datum -/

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

variable {m : Family} {E : ℝ}

theorem PassageBox.flights (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∃ R ∈ Ioc (0:ℝ) 1,
    ∃ U, SurfaceBounds ip.rp.fc U ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y Q w,
      FirstCorrection ip m n x y Q w →
      Flight P.layer.S P.layer.J P.layer.q₀ n e x (contact p n m x) (m.run n e x)
        H A (unitOf e) P.M w K C L R U P.C := by
  obtain ⟨K,hk,C,hc,L,hl,R,hr,hd⟩ := P.departure hh H A
  obtain ⟨U,hu⟩ := surface_bounds ip.rp.fc
  refine ⟨K,hk,C,hc,L,hl,R,hr,U,hu,?_⟩
  filter_upwards [hd,flight_scale K (flightCost P.layer.S P.layer.J B.ρ P.M A U)]
    with e he h₁ n x hx y Q w h
  exact ⟨he n x hx y Q w h,hu,P.speed,P.level,h₁⟩

def crossing (p : Model) (B : Box) (m : Family) (E : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E, let r := m.run n e x
    avg (r.u r.t) = B.ρ ∧ ∃ v ≥ B.ρ^2/64, HasDerivAt (fun y => avg (r.u y)) v r.t

theorem PassageBox.crosses (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ E' ∈ Ioc (0:ℝ) E, crossing p B m E' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf⟩ := P.flights hh H A
  have he := P.layer.window.hE
  obtain ⟨d,hd,hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' he).mp hf
  refine ⟨min E d,⟨lt_min he hd,min_le_left _ _⟩,?_⟩
  intro n x hx e he'
  obtain ⟨y,Q,w,h,_⟩ := P.layer.correction n hx
  have h₀ := hu (show e ∈ Ioo 0 d from ⟨he'.1,he'.2.trans_le (min_le_right _ _)⟩) n x hx y Q w h
  exact ⟨h₀.hit,h₀.transverse⟩

end FoldExit.Inner
