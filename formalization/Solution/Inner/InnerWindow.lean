module

public import Solution.Inner.CompactBounds

public section

/-! # The uniform inner window (2.12) -/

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

theorem PassageBox.inner_window {m : Family} {E : ℝ} (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip)
    {E' : ℝ} (he : 0 < E') : innerWindow p B m standardAiry E' := by
  obtain ⟨K,hk,C,hc,ha⟩ := P.arrival hh H A
  obtain ⟨U,hu⟩ := surface_bounds ip.rp.fc
  obtain ⟨L,hl⟩ := graph_remainder ip
  intro R _ σ hσ
  obtain ⟨N,_,hf⟩ := compact_profile K C R hσ
  let D := starFactor P.layer A P.M
  let F := windowFactor A P.layer.S.Y U D L K N P.M
  obtain ⟨d,hd,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' he).mp
    (ha.and (compact_range K C R hσ))
  refine ⟨max 1 F,zero_lt_one.trans_le (le_max_left _ _),min E' d,
    ⟨lt_min he hd,min_le_left _ _⟩,?_⟩
  intro n x hx e he' z j r τ hτ
  obtain ⟨h₁,h₂⟩ := hsub (show e ∈ Ioo 0 d from ⟨he'.1,he'.2.trans_le (min_le_right _ _)⟩)
  obtain ⟨y,Q,w,h,_⟩ := P.layer.correction n hx
  have hu' := h₁ n x hx y Q w h
  let q := ScalarData.ofContact ip.rp.fc n (contact p n m x) w
  have hw := h.star_size P.layer A hh hx P.path
  unfold j at hτ ⊢
  rw [P.layer.window.graph] at hτ ⊢
  have hτ' : τ ∈ Icc (-R) (q.pole-σ) := hτ
  obtain ⟨ht,hfast,hslow⟩ := hu'.compact (s := τ) hu hl hw h₂
    (hf q hu'.estimates.coeff hu'.control τ hτ') hτ'
  have he₀ := (zero_lt_one.trans_le h₂.log).le
  exact ⟨ht,hfast.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 F) (sq_nonneg _)) he₀),hslow.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 F) he'.1.le) he₀)⟩

end FoldExit.Inner
