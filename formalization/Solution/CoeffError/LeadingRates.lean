module

public import Solution.CoeffError.RankPadding

public section

/-! # Finite, affine and compact-set rates for the first three coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
variable {h : Setup ip B m E b θ I}
variable {r δ c E' : ℝ} {A₀ : Airy} {f : ℕ → Input → Exit} {U : Set Input}

theorem finite_leading (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (hi : I.idx = some j) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : expansion p ⟨B.b,B.ρ,r,δ⟩ m A₀ f E') :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    ∃ K > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B',
      leading (terms p n B' m A₀ f x) (terms p 0 B' m A₀ f x) ≤ K*rate p n j := by
  obtain ⟨K,hK,hb⟩ := all_leading h hu H (p.h+j+1) hr hd he
  refine ⟨K*2,by positivity,?_⟩
  intro n hn x hx
  have ht := hb n hn x hx
  rw [Leakage.entryRate_eq hi,resolution,zero_div,add_zero] at ht
  rw [mul_assoc,two_mul]
  exact ht

lemma integer_tail (p : Model) (n : ℕ) (c : ℝ) {l : ℕ} (hl : c ≤ l) :
    1/q p n ^ l ≤ q p n ^ (-c) := by
  rw [Real.rpow_neg (q_pos p n).le,one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos (q_pos p n) _)
    ((Real.rpow_le_rpow_of_exponent_le (q_ge_one _ _) hl).trans_eq (Real.rpow_natCast _ _))

theorem affine_leading (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (hi : I.idx = none) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : expansion p ⟨B.b,B.ρ,r,δ⟩ m A₀ f E') (c : ℝ) :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    ∃ K > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B',
      leading (terms p n B' m A₀ f x) (terms p 0 B' m A₀ f x) ≤ K * q p n ^ (-c) := by
  obtain ⟨l,hl⟩ := exists_nat_gt c
  obtain ⟨K,hK,hb⟩ := all_leading h hu H l hr hd he
  refine ⟨K,hK,?_⟩
  intro n hn x hx
  have ht := hb n hn x hx
  rw [Leakage.entryRate_affine hi,zero_div,zero_add] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (integer_tail p n c hl.le) hK.le)

lemma small_tail (hL : 0 < p.L) (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n in atTop, 1 / q p n ^ (j+1) ≤ c*(1/q p n^j) := by
  obtain ⟨N,hN,h⟩ := Wave.mu_large hL (1/c)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hq := q_pos p n
  have he : 1/c ≤ q p n := (h n hn).trans (le_add_of_nonneg_left zero_le_one)
  have ht : 1/q p n ≤ c := by rw [div_le_iff₀ hq,mul_comm]; exact (div_le_iff₀ hc).mp he
  rw [pow_succ,mul_comm,← div_div,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem compact_leading (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (hi : I.idx = some j) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (hs : U ⊆ ball p ⟨B.b,B.ρ,r,δ⟩) (hc : IsCompact U) (A₀ : Airy) (f : ℕ → Input → Exit) :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    uniform U (fun n x => leading (terms p n B' m A₀ f x) (terms p 0 B' m A₀ f x))
      (fun n => rate p n j) := by
  intro B' c hc'
  obtain ⟨K,hK,hb⟩ := low_order h hu H (p.h+j+1+1) A₀
  have hp : 0 < c/2/K := by positivity
  filter_upwards [compact_clocks h.H h.W.region h.heR h.hh h.smooth hc 2 hp,
    Leakage.large_eventually ip.rp.fc.fb.hL,small_tail ip.rp.fc.fb.hL hp (p.h+j+1)] with n hn hl ht
  intro x hx
  have hx' := hs hx
  have hu' := subball (p := p) (le_min_iff.mp hr).1 (le_min_iff.mp hd).1 hx'
  have ht' : LocalFlow.tiny p B.b b x :=
    ⟨hx'.2.1.trans (le_min_iff.mp hr).2,hx'.2.2.trans (le_min_iff.mp hd).2⟩
  refine (hb hl hp.le hn x ⟨hx,hu'⟩ ht' f).trans ?_
  rw [amplitude,Leakage.entryRate_eq hi,resolution,zero_div,add_zero,rate]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hK.le).trans_eq (by field_simp; ring)

end FoldExit.CoeffError
