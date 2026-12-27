module

public import Solution.Correction.RetainedSlow

@[expose] public section

/-! # The integrated reduced error two orders above the dual norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

theorem Patch.pointwise_gap (H : Patch h) :
    ∃ A > (0:ℝ), ∃ K > (0:ℝ), ∀ {n : ℕ}, Leakage.Large p n →
      ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
        distance p m n x t ≤ scale p n*(pulse p n t*A+K) := by
  obtain ⟨A,hA,C,hC,hb⟩ := H.slow_tail
  obtain ⟨L,hL,hl⟩ := H.retained
  refine ⟨A,hA,Real.exp L*(C+L+L*(2*A)),by positivity,?_⟩
  intro n hn x hx hy t ht
  have hs := scale_pos p n
  refine (subtract_pulse hn ⟨H.pos.le,H.one hx⟩ hL
    (show 0 ≤ scale p n*A by positivity) (show 0 ≤ scale p n*(C+L) by positivity)
    (H.continuous_distance n hx) ?_ t ht).trans_eq (by ring)
  intro s hs'
  have he : diffSlow p m n x s = high n (slowPath p m 0 x s)+
      (proj n (slowPath p m 0 x s)-slowPath p m n x s) := by unfold diffSlow high; abel
  rw [distance,he,map_add]
  exact (norm_add_le _ _).trans
    ((add_le_add (hb hn x hx hy _ hs') (hl n x hx hy _ hs')).trans_eq (by ring))

theorem Patch.integrated_gap (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n : ℕ}, Leakage.Large p n →
      ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
        ∫ s in (0:ℝ)..t, distance p m n x s ≤ scale p n*C := by
  obtain ⟨A,hA,K,hK,hb⟩ := H.pointwise_gap
  refine ⟨2*A+K,by positivity,?_⟩
  intro n hn x hx hy t ht
  exact integrate_pulse hn ⟨ht.1,ht.2.trans (H.one hx)⟩ hA.le hK.le (scale_pos _ _).le
    ((H.continuous_distance n hx).mono (Icc_subset_Icc_right ht.2))
    fun s hs => hb hn x hx hy s (Icc_subset_Icc_right ht.2 hs)

def errorWeight (p : Model) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  distance p m n x t + scale p n

lemma error_pos (p : Model) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :
    0 < errorWeight p m n x t := add_pos_of_nonneg_of_pos (norm_nonneg _) (scale_pos _ _)

lemma Patch.error_bound (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n : ℕ}, Leakage.Large p n →
      ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
        ∫ s in (0:ℝ)..t, errorWeight p m n x s ≤ scale p n*C := by
  obtain ⟨A,hA,hb⟩ := H.integrated_gap
  refine ⟨A+1,by positivity,?_⟩
  intro n hn x hx hy t ht
  unfold errorWeight
  rw [intervalIntegral.integral_add
    (((H.continuous_distance n hx).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_add,mul_one]
  exact add_le_add (hb hn x hx hy t ht) (mul_le_of_le_one_left (scale_pos _ _).le
    (ht.2.trans (H.one hx)))

end FoldExit.Correction
