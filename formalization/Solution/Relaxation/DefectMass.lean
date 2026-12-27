module

public import Solution.Relaxation.RootTangent

@[expose] public section

/-! # Dominated convergence for reaction errors on the stretched interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}

lemma stretched_mem (he : 0 < ε) (hs : s ∈ Icc 0 τ) : s/ε ∈ Icc 0 (τ/ε) :=
  ⟨div_nonneg hs.1 he.le,div_le_div_of_nonneg_right hs.2 he.le⟩

lemma mass_limit {F : ℕ → ℝ → ℝ} (ht : 0 < τ)
    (hb : ∀ᶠ i in atTop, 0 < e i ∧ Majorant (τ/e i) (F i) ∧ ∀ t ∈ Icc 0 (τ/e i), F i t ≤ C)
    (hl : ∀ s ∈ Ioc 0 τ, Tendsto (fun i => F i (s/e i)) atTop (𝓝 0)) :
    Tendsto (fun i => mass (e i) (τ/e i) (F i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => ∫ s in Ioc 0 τ, F i (s/e i)) atTop (𝓝 (∫ _ in Ioc 0 τ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const (measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [hb] with i hi
      have hc : ContinuousOn (fun s => F i (s/e i)) (Ioc 0 τ) :=
        hi.2.1.cont.comp (by fun_prop : ContinuousOn (fun r => r/e i) (Ioc 0 τ))
          (fun _ hs => stretched_mem hi.1 (Ioc_subset_Icc_self hs))
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hb] with i hi
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
      have hm := stretched_mem hi.1 (Ioc_subset_Icc_self hs)
      rw [Real.norm_eq_abs,abs_of_nonneg (hi.2.1.nn _ hm)]
      exact hi.2.2 _ hm
    exact (ae_restrict_mem measurableSet_Ioc).mono hl
  rw [integral_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hb] with i hi
  rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_comp_div (F i) hi.1.ne',
    zero_div,smul_eq_mul,mass]

def Bounded (D : Trial p ε T w) (C : ℝ) :=
  ∀ t ∈ Icc 0 T, ‖D.ξ t‖ ≤ C ∧ ‖D.η t‖ ≤ C ∧ ‖D.f t‖ ≤ C ∧ ‖D.g t‖ ≤ C

lemma product_size (hl : 0 < p.L) (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ C) :
    ‖mulX p u v‖ ≤ ‖mulXCLM p hl‖ * A * C :=
  ((mulXCLM p hl).le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg (mulXCLM p hl))) hv
      (norm_nonneg _) (mul_nonneg (norm_nonneg (mulXCLM p hl)) ((norm_nonneg _).trans hu)))

lemma double_size (hu : ‖u‖ ≤ A) : ‖(2:ℝ) • u‖ ≤ 2*A := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

def defectCap (ip : IncomingParams p) (C : ℝ) :=
  let b := ‖mulXCLM p ip.rp.fc.fb.hL‖
  let R := ip.R_inc
  (b*(2*R)*C + C + C) + (b*(b*R*R)*C + b*(2*(b*R*R))*C + C)

lemma defect_bound (P : Motion h x y ε T) (D : Trial p ε T w)
    (hb : Bounded D C) (ht : t ∈ Icc 0 T) :
    D.defect (m.run 0 ε x) t ≤ defectCap ip C := by
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x P.base ε P.param).small_fields t ⟨ht.1,ht.2.trans P.live.1⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb t ht
  have hl := ip.rp.fc.fb.hL
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ h₃))
    ((norm_sub_le _ _).trans (add_le_add ?_ h₄))
  · exact (norm_sub_le _ _).trans (add_le_add (product_size hl (double_size hu.le) h₁) h₂)
  · exact (norm_Q_le _).trans ((norm_add_le _ _).trans
      (add_le_add (product_size hl (product_size hl hv.le hv.le) h₁)
        (product_size hl (double_size (product_size hl hu.le hv.le)) h₂)))

end FoldExit.Relaxation
