module

public import Solution.Separation.JointSeparation
public import Solution.History.UniformThird
public import Solution.Memory.Passage

@[expose] public section

/-! # Heat equations with an integrable square-root coefficient -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}

def growth (K : ℝ) := Real.exp (2*K)

lemma growth_pos (K : ℝ) : 0 < growth K := Real.exp_pos _

def weight (K T s : ℝ) := K*(Real.sqrt (T-s))⁻¹

lemma weight_nn (hk : 0 ≤ K) (T s : ℝ) : 0 ≤ weight K T s := by unfold weight; positivity

lemma initial_segment (ht : t ∈ Ico 0 T) : Icc 0 t ⊆ Ico (0:ℝ) T :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩

structure Controlled (p : Model) (T K : ℝ) (u : X) (f U : ℝ → X) : Prop where
  time : T ∈ Ioc 0 1
  cost : 0 ≤ K
  eqn : mild p 0 1 0 (Ico 0 T) u f U
  bound : ∀ t ∈ Ico 0 T, ‖f t‖ ≤ weight K T t * ‖U t‖

lemma Controlled.stable (h : Controlled p T K u f U) (ht : t ∈ Ico 0 T) :
    ‖U t‖ ≤ growth K*‖u‖ := by
  have he := heat_gronwall ht.1 ht.2 (by rw [sub_zero]; exact h.time.2) h.cost le_rfl
    (mild_mono h.eqn (initial_segment ht)) (fun x hx =>
      ⟨f x,h.bound x (initial_segment ht hx),by simp [spatial,coef]⟩)
  simpa only [mul_zero,add_zero,growth] using he

lemma Controlled.rate (h : Controlled p T K u f U) (ht : t ∈ Ico 0 T) :
    ‖f t‖ ≤ weight K T t * (growth K*‖u‖) :=
  (h.bound _ ht).trans (mul_le_mul_of_nonneg_left (h.stable ht) (weight_nn h.cost _ _))

lemma Controlled.integrable (h : Controlled p T K u f U) (hc : ContinuousOn f (Ico 0 T)) :
    IntegrableOn f (Ioc 0 T) := by
  have hi := ((half_weight h.time.1.le le_rfl).1.const_mul K).mul_const (growth K*‖u‖)
  have hv := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.time.1.le).mp hi
  unfold IntegrableOn at *
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hv ⊢
  exact hv.mono' ((hc.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht => h.rate (Ioo_subset_Ico_self ht))

lemma Controlled.limit (h : Controlled p T K u f U) (hc : ContinuousOn f (Ico 0 T)) :
    ∃ v, Tendsto (fun r => U (T-r)) (𝓝[>] (0:ℝ)) (𝓝 v) := by
  have hq : Summable (fun j => q p j * ((0:X) j)^2) := by simp
  simpa only [smul_zero,sub_zero] using logarithmic_limit h.time.1 hq h.eqn
    (by simpa only [smul_zero,add_zero] using h.integrable hc)

lemma Controlled.restart (h : Controlled p T K u f U) (ht : t ∈ Ico 0 T)
    (hs : s ∈ Icc 0 t) :
    ‖U t-heat p (t-s) (U s)‖ ≤ 2*Real.sqrt (T-s)*K*growth K*‖u‖ := by
  have hm := mild_restrict_right zero_le_one hs.1 hs.2 (mild_mono h.eqn (initial_segment ht))
  have he := (hm.2.2 t (right_mem_Icc.mpr hs.2)).2.2
  simp only [one_mul] at he
  rw [he,add_sub_cancel_left]
  obtain ⟨hi,hv⟩ := half_weight hs.2 ht.2.le
  refine (intervalIntegral.norm_integral_le_of_norm_le hs.2 ?_
    ((hi.const_mul K).mul_const (growth K*‖u‖))).trans ?_
  · exact ae_of_all _ fun x hx => (norm_heat_le p (sub_nonneg.mpr hx.2) _).trans
      (h.rate ⟨hs.1.trans hx.1.le,hx.2.trans_lt ht.2⟩)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,hv]
  have hk := h.cost
  have hg := growth_pos K
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk (Real.sqrt_nonneg (T-t))) hg.le)
    (norm_nonneg u)]

end FoldExit.Sensitivity
