module

public import Solution.Correction.VariationBound

public section

/-! # The integrated first-variation comparison at negative order -/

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

lemma Patch.continuous_error (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) :
    ContinuousOn (errorWeight p m n x) (Icc 0 H.d) :=
  (H.continuous_distance n hx).add continuousOn_const

lemma Patch.drive_gap (H : Patch h) :
    ∃ L > (0:ℝ), ∀ {n x Z Z' P P' w w'}, Variation H n x Z P w → Variation H 0 x Z' P' w' →
      ∀ t ∈ Icc 0 H.d, weak p (order p) (drive ip m 0 x P' t-drive ip m n x P t) ≤
        L*weak p (order p) (P' t-P t)+L*errorWeight p m n x t := by
  obtain ⟨M,hM,hp⟩ := H.variation_order le_rfl
  obtain ⟨A,ha,hs⟩ := H.pair_source
  obtain ⟨L,hl,hd⟩ := H.pair_drift (add_pos hM one_pos)
  refine ⟨L+A,by positivity,?_⟩
  intro n x Z Z' P P' w w' r r' t ht
  let W := lower p (order p+2)
  have hu := W.continuous.comp_continuousOn (r'.continuous.sub r.continuous)
  have hv : ContinuousOn (fun s => weak p (order p) (P' s-P s)) (Icc 0 H.d) :=
    (W.continuous.comp_continuousOn (r'.equation.2.1.sub r.equation.2.1)).norm
  have hg : ContinuousOn (fun s => (L+A)*weak p (order p) (P' s-P s)+
      (L+A)*errorWeight p m n x s) (Icc 0 H.d) :=
    (continuousOn_const.mul hv).add (continuousOn_const.mul (H.continuous_error n r.member))
  apply (sob_zero (p := p)).mp
  refine at_start H.pos hu hg ?_ ht
  intro s hs'
  have hx := Ioc_subset_Icc_self hs'
  let ε := weak p (order p) (P' s-P s)+errorWeight p m n x s
  have he : errorWeight p m n x s ≤ ε := le_add_of_nonneg_left (weak_nonneg _ _ _)
  have hn := (error_pos _ _ _ _ _).le.trans he
  have hm := le_add_of_nonneg_right (a := M) zero_le_one
  have hw : Weak p ε (P s) (P' s) (M+1) := by
    exact ⟨(hp r s hx).mono hm,(hp r' s hx).mono hm,
      (le_add_of_nonneg_right (a := weak p (order p) (P' s-P s)) (error_pos p m n x s).le).trans
        (le_mul_of_one_le_left hn (le_add_of_nonneg_left hM.le))⟩
  have hh := (hd (r.atTime hx) he (r.projected hx) hw).add
    ((hs (r.atTime hx) hs'.1).enlarge he)
  rw [← mul_add]
  exact sob_zero.mpr hh.gap

theorem Patch.variation_gap (H : Patch h) :
    ∃ K > (0:ℝ), ∀ {n x Z Z' P P' w w'}, Leakage.Large p n →
      Variation H n x Z P w → Variation H 0 x Z' P' w' → ∀ t ∈ Icc 0 H.d,
        weak p (order p) (P' t-P t) ≤ scale p n*K := by
  obtain ⟨A,ha,hI⟩ := H.memory_gap
  obtain ⟨C,hc,he⟩ := H.error_bound
  obtain ⟨L,hl,hb⟩ := H.drive_gap
  refine ⟨(A+L*C)*Real.exp L,by positivity,?_⟩
  intro n x Z Z' P P' w w' hn r r' t ht
  have hm := lower_mild zero_le_one (Incoming.mild_sub r'.equation
    (unrestricted r.equation)) (order p+2)
  have hi := hI r.frozen r'.frozen r.data.integrable r'.data.integrable
  have hs := scale_pos p n
  have hg : ContinuousOn (fun s => L*errorWeight p m n x s) (Icc 0 H.d) :=
    continuousOn_const.mul (H.continuous_error n r.member)
  refine (norm_growth hm ht (H.one r.member) hl.le hi
    (by positivity : 0 ≤ L*(scale p n*C)) hg ?_ (hb r r')).trans_eq (by ring)
  intro s hs'
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (he hn x r.member r.near s hs') hl.le

end FoldExit.Correction
