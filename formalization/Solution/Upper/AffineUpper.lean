module

public import Solution.Upper.RankInterval

@[expose] public section

/-! # One cutoff for all inverse powers in the affine case -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

def rapid (p : Model) (B : Box) (m : Family) (b E' : ℝ) :=
  ∀ c > (0:ℝ), ∃ M > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B, LocalFlow.tiny p B.b b x →
    ∀ e ∈ Ioo 0 E', size (actual n m e x-actual 0 m e x) ≤
      M*(q p n ^ (-c) + e/q p n^(p.h+1))

lemma affine_weight (ha : 0 < A) (he : A ≤ e) (c : ℝ) :
    1/q p n^(p.h+1) + e/q p n^(p.h+1) ≤ (1/A+1)*(q p n ^ (-c) + e/q p n^(p.h+1)) := by
  have hp := pow_pos (q_pos p n) (p.h+1)
  have hh := div_le_div_of_nonneg_right ((one_le_div ha).mpr he) hp.le
  have ho := Real.rpow_pos_of_pos (q_pos p n) (-c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ho.le)
    (by positivity : 0 ≤ 1/A+1))
  exact (add_le_add hh le_rfl).trans_eq (by ring)

theorem affine_upper (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (hi : I.idx = none) :
    ∃ E' ∈ Ioc 0 E, rapid p B m b E' := by
  obtain ⟨E',he',K,hK,hb⟩ := rank_interval h Q G₀ H (p.h+1)
  refine ⟨E',he',?_⟩
  intro c _
  obtain ⟨l,hl⟩ := exists_nat_gt c
  obtain ⟨a,ha,M,hM,hm⟩ := rank_interval h Q G₀ H l
  refine ⟨max M (K*(1/a+1)),hM.trans_le (le_max_left _ _),?_⟩
  intro n hn x hx hy e he
  have hp := Real.rpow_pos_of_pos (q_pos p n) (-c)
  have hq := div_pos he.1 (pow_pos (q_pos p n) (p.h+1))
  by_cases ht : e < a
  · have hs := hm n hn x hx hy e ⟨he.1,ht⟩
    rw [Leakage.entryRate_affine hi] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left (add_le_add (integer_tail p n c hl.le) le_rfl) hM.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_pos hp hq).le))
  have hs := hb n hn x hx hy e he
  rw [Leakage.entryRate_affine hi] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (affine_weight ha.1 (le_of_not_gt ht) c) hK.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_pos hp hq).le

end FoldExit.Upper
