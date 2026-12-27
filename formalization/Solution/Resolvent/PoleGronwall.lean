module

public import Solution.Resolvent.TangentNorm

public section

/-! # A Gronwall bound keeping the initial gap outside the logarithm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}

lemma pole_growth (ht : t ∈ Ico a T) (ha : T-a ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : mild p n 1 a (Icc a t) w V U)
    (hb : ∀ x ∈ Icc a t, ‖V x‖ ≤ L*(Real.sqrt (T-x))⁻¹*(‖U x‖+δ) + K*(T-x)⁻¹) :
    ‖U t‖+δ ≤ Real.exp (2*L)*(‖w‖+δ+K*logWeight (T-t)) := by
  have hg := hm.2.1.norm.add (continuousOn_const (c := δ))
  have := logWeight_pos (T-t)
  apply half_gronwall ht.1 ht.2 ha hL (by positivity) hg
  intro y hy
  have hh : Icc a y ⊆ Icc a t := Icc_subset_Icc_right hy.2
  have hx (x) (hu : x ∈ Icc a y) : 0 < T-x := sub_pos.mpr ((hh hu).2.trans_lt ht.2)
  have hc : ContinuousOn (fun x => T-x) (Icc a y) := by fun_prop
  have h₁ : ContinuousOn (fun x => L*(Real.sqrt (T-x))⁻¹*(‖U x‖+δ)) (Icc a y) :=
    (continuousOn_const (c := L) |>.mul (hc.sqrt.inv₀
    fun _ hu => (Real.sqrt_pos.mpr (hx _ hu)).ne')).mul (hg.mono hh)
  have h₂ : ContinuousOn (fun x => K*(T-x)⁻¹) (Icc a y) :=
    (continuousOn_const (c := K)).mul (hc.inv₀ fun _ hu => (hx _ hu).ne')
  have he := heat_majorant hm hy (h₁.add h₂) fun x hu => hb x (hh hu)
  simp only [Pi.add_apply] at he ⊢
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable_of_Icc hy.1)
    (h₂.intervalIntegrable_of_Icc hy.1),intervalIntegral.integral_const_mul K,
    (pole_weight hy.1 (hy.2.trans_lt ht.2)).2] at he
  have hs : Real.log (T-a)-Real.log (T-y) ≤ logWeight (T-t) := by
    have h₃ := Real.log_nonpos (sub_nonneg.mpr (ht.1.trans ht.2.le)) ha
    have h₄ := Real.log_le_log (sub_pos.mpr ht.2) (sub_le_sub_left hy.2 T)
    unfold logWeight
    linarith only [h₃,h₄,neg_le_abs (Real.log (T-t))]
  linarith only [he,mul_le_mul_of_nonneg_left hs hK]

lemma sob_growth (hL : 0 < p.L) (ht : t ∈ Ico a T) (ha : T-a ≤ 1)
    (hK : 0 ≤ K) (hl : 0 ≤ L) (hm : mild p n 1 a (Icc a t) w V U)
    (hw : Sob p j w C) (hh : ∀ x ∈ Icc a t, Sob p (j+2) (U x) A)
    (hb : ∀ x ∈ Icc a t, ∀ M, Sob p j (U x) M →
      Sob p j (V x) (L*(Real.sqrt (T-x))⁻¹*M + K*(T-x)⁻¹)) :
    Sob p j (U t) (Real.exp (2*L)*(C+1+K*logWeight (T-t))) := by
  obtain ⟨N,_,he⟩ := finite_approx hL j A one_pos
  have hi := lifted_mild zero_le_one hm N j
  have hg := pole_growth ht ha hK hl zero_le_one hi
    (fun x hx => lift_bound (hb x hx _ (he _ (hh x hx))) N)
  refine (he _ (hh t (right_mem_Icc.mpr ht.1))).mono (hg.trans ?_)
  gcongr
  exact lift_bound hw N

end FoldExit.Resolvent
