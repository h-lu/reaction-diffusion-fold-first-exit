module

public import Solution.Memory.InitialSignal

@[expose] public section

/-! # A short-time estimate with an integrable square-root singularity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

lemma short_integral (ht : t ∈ Ico 0 T) (hK : 0 ≤ K) :
    IntervalIntegrable (fun r => K*(Real.sqrt (T-r))⁻¹) volume 0 t ∧
    (∫ r in (0:ℝ)..t, K*(Real.sqrt (T-r))⁻¹) ≤ 2*Real.sqrt T*K := by
  have hp : ∀ x ∈ Icc 0 t, 0 < T-x := fun x hx => sub_pos.mpr (hx.2.trans_lt ht.2)
  have hc : ContinuousOn (fun r => T-r) (Icc (0:ℝ) t) := by fun_prop
  have hi := (continuousOn_const (c := K)).mul (hc.sqrt.inv₀ fun x hx =>
    (Real.sqrt_pos.mpr (hp x hx)).ne')
  refine ⟨hi.intervalIntegrable_of_Icc ht.1,?_⟩
  have he : (∫ r in (0:ℝ)..t, K*(Real.sqrt (T-r))⁻¹) =
      -2*K*Real.sqrt (T-t)- -2*K*Real.sqrt (T-0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -2*K*Real.sqrt (T-x))
    · intro x hx
      rw [uIcc_of_le ht.1] at hx
      exact ((((hasDerivAt_id' x).const_sub T).sqrt (hp x hx).ne').const_mul (-2*K)).congr_deriv
        (by ring)
    exact hi.intervalIntegrable_of_Icc ht.1
  rw [he,sub_zero]
  linarith only [mul_nonneg hK (Real.sqrt_nonneg (T-t))]

structure ShortFlow (p : Model) (T K : ℝ) (ξ : X) (W y : ℝ → X) : Prop where
  pos : 0 < T
  rate : 0 ≤ K
  small : 2*Real.sqrt T*K ≤ 1/2
  path : ∀ t ∈ Ico (0:ℝ) T, mild p 0 1 0 (Icc 0 t) ξ W y
  bound : ∀ t ∈ Ico (0:ℝ) T, ‖W t‖ ≤ K*(Real.sqrt (T-t))⁻¹*‖y t‖

lemma ShortFlow.increment (h : ShortFlow p T K ξ W y) (ht : t ∈ Ico (0:ℝ) T)
    (hM : 0 ≤ M) (hm : ∀ r ∈ Icc (0:ℝ) t, ‖y r‖ ≤ M) :
    ‖y t-heat p t ξ‖ ≤ 2*Real.sqrt T*K*M := by
  have he := ((h.path t ht).2.2 t (right_mem_Icc.mpr ht.1)).2.2
  simp only [one_mul,sub_zero] at he
  rw [he,add_sub_cancel_left]
  obtain ⟨hi,hu⟩ := short_integral ht (mul_nonneg h.rate hM)
  refine le_trans (b := ∫ r in (0:ℝ)..t, K*M*(Real.sqrt (T-r))⁻¹) ?_
    (hu.trans_eq (by ring))
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) hi
  intro r hr
  have hr' := Ioc_subset_Icc_self hr
  refine (norm_heat_le p (sub_nonneg.mpr hr.2) _).trans
    ((h.bound _ ⟨hr.1.le,hr.2.trans_lt ht.2⟩).trans ?_)
  rw [mul_right_comm K M]
  exact mul_le_mul_of_nonneg_left (hm r hr') (mul_nonneg h.rate (by positivity))

lemma ShortFlow.short (h : ShortFlow p T K ξ W y) (ht : t ∈ Ico (0:ℝ) T) :
    ‖y t-heat p t ξ‖ ≤ 4*Real.sqrt T*K*‖ξ‖ := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) (h.path t ht).2.1.norm
  have hi := h.increment (show r ∈ Ico 0 T from ⟨hr.1,hr.2.trans_lt ht.2⟩)
    (norm_nonneg (y r)) (fun _ hs => hm (Icc_subset_Icc_right hr.2 hs))
  have hc := (norm_le_norm_sub_add (y r) (heat p r ξ)).trans (add_le_add
    (hi.trans (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))) (norm_heat_le p hr.1 _))
  have hb : ‖y r‖ ≤ 2*‖ξ‖ := by linarith only [hc]
  exact (h.increment ht (by positivity : 0 ≤ 2*‖ξ‖) (fun _ hs => (hm hs).trans hb)).trans_eq
    (by ring)

lemma ShortFlow.endpoint (h : ShortFlow p T K ξ W y)
    (hw : Tendsto (fun d => y (T-d)) (𝓝[>] (0:ℝ)) (𝓝 w)) :
    ‖w-heat p T ξ‖ ≤ 4*Real.sqrt T*K*‖ξ‖ := by
  have hv := heat_from_left (v:=ξ) p h.pos
  simp only [sub_zero] at hv
  refine le_of_tendsto (hw.sub hv).norm ?_
  filter_upwards [Ioo_mem_nhdsGT h.pos] with d hd
  exact h.short ⟨sub_nonneg.mpr hd.2.le,sub_lt_self _ hd.1⟩

end FoldExit.Memory
