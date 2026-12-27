module

public import Solution.Correction.VariationPatch

public section

/-! # Uniform Sobolev bounds for the first variation up to the initial endpoint -/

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
variable {P' : ℝ → X}

lemma norm_growth (hm : mild p n 1 0 (Icc 0 T) w V U)
    (ht : t ∈ Icc 0 T) (hT : T ≤ 1) (hk : 0 ≤ K) (ha : ‖w‖ ≤ A) (hc : 0 ≤ C)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hi : ∀ s ∈ Icc 0 T, ∫ r in (0:ℝ)..s, g r ≤ C)
    (hb : ∀ s ∈ Icc 0 T, ‖V s‖ ≤ K*‖U s‖ + g s) :
    ‖U t‖ ≤ (A+C)*Real.exp K := by
  have hn := hm.2.1.norm
  have hA := (norm_nonneg _).trans ha
  have hg' : ContinuousOn (fun s => K*‖U s‖) (Icc 0 T) := (continuousOn_const (c := K)).mul hn
  have hh : 0 ≤ A+C := add_nonneg hA hc
  refine (gronwall_exp_le (ht.1.trans ht.2) hk hh hn ?_ t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk
      (ht.2.trans hT))) hh)
  intro s hs
  have hi' : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  refine (mild_majorant hm hs (hg'.add hg) hb).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add ((hg'.mono hi').intervalIntegrable_of_Icc hs.1)
    ((hg.mono hi').intervalIntegrable_of_Icc hs.1),intervalIntegral.integral_const_mul]
  linarith only [ha,hi s hs]

lemma Patch.variation_zero (H : Patch h) :
    ∃ M > (0:ℝ), ∀ {n x Z P w}, Variation H n x Z P w → ∀ t ∈ Icc 0 H.d,
      Sob p 0 (P t) M := by
  obtain ⟨A,ha,hI⟩ := H.memory_bound
  obtain ⟨C,hc,hs⟩ := H.closed_source
  obtain ⟨L,hl,hd⟩ := H.drift_bound (Nat.zero_le _)
  refine ⟨(A+C)*Real.exp L,by positivity,?_⟩
  intro n x Z P w r t ht
  have hm := hI r.frozen r.data.integrable
  apply sob_zero.mpr
  refine norm_growth r.equation ht (H.one r.member) hl.le hm.norm hc.le
    (continuousOn_const (c := C)) ?_ ?_
  · intro s hs'
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left hc.le (hs'.2.trans (H.one r.member))
  intro s hs'
  have he := hd (r.atTime hs') (r.projected hs') (sob_zero.mpr (le_refl ‖P s‖))
  exact (sob_add he ((hs (r.atTime hs')).drop (Nat.zero_le _))).norm

theorem Patch.variation_order (H : Patch h) (hj : j ≤ order p) :
    ∃ M > (0:ℝ), ∀ {n x Z P w}, Variation H n x Z P w → ∀ t ∈ Icc 0 H.d,
      Sob p j (P t) M := by
  induction j with
  | zero => exact H.variation_zero
  | succ j ih =>
    have hj' := (Nat.le_succ _).trans hj
    obtain ⟨M,hM,hp⟩ := ih hj'
    obtain ⟨A,ha,hI⟩ := H.memory_bound
    obtain ⟨C,hc,hs⟩ := H.closed_source
    obtain ⟨L,hl,hd⟩ := H.drift_bound hj'
    obtain ⟨K,hk⟩ := gain_exists
    have := hk.1
    refine ⟨A+K*(2*M+3*(L*M+C)),by positivity,?_⟩
    intro n x Z P w r t ht
    refine hk.bounded one_pos ht (by positivity) r.equation r.continuous ?_
      ((hI r.frozen r.data.integrable).drop hj) (hp r)
    intro s hs'
    rw [one_mul]
    exact sob_add (hd (r.atTime hs') (r.projected hs') (hp r s hs'))
      ((hs (r.atTime hs')).drop hj')

end FoldExit.Correction
