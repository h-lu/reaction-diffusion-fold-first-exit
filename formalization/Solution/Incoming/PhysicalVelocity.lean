module

public import Solution.Incoming.OperatorWindow

public section

/-! # Strong derivatives on the positive part of the stopped trajectory -/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e T t : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run}

lemma mild_left_holder {d : ℝ} {y f : ℝ → X} {w : X} (hd : 0 < d) (ht : t ∈ Ioo 0 T)
    (hm : mild p n d 0 (Icc 0 T) w f y) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (t/2) t, ‖y s-y t‖ ≤ C*Real.sqrt (t-s) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM' := (norm_nonneg _).trans (hM t (Ioo_subset_Icc_self ht))
  obtain ⟨C,hC,hh⟩ := mild_holder_half hd (half_pos ht.1)
    ((half_lt_self ht.1).trans ht.2).le hM' (mild_mono hm Ico_subset_Icc_self)
    (hf.mono Ico_subset_Icc_self) (fun _ hs => hM _ (Ico_subset_Icc_self hs))
  refine ⟨C,hC,?_⟩
  intro s hs
  rw [norm_sub_rev]
  exact hh s ⟨hs.1,hs.2.trans_lt ht.2⟩ t ⟨(half_lt_self ht.1).le,ht.2⟩ hs.2

lemma Entry.small_fields (h : Entry S J q₀ n e x z r) :
    ∀ s ∈ Icc 0 r.t, ‖r.u s‖ < ip.R_inc ∧ ‖r.v s‖ < ip.R_inc := by
  intro s hs
  have hh := S.hRD.trans D.hinc
  obtain ⟨hu,hv⟩ := h.stopped.small s hs
  exact ⟨hu.trans_le hh,hv.trans_le hh⟩

lemma fast_derivative {w : X} {f y : ℝ → X} {C : ℝ} (ht : t ∈ Ioo 0 T)
    (hm : mild p n 1 0 (Icc 0 T) w f y)
    (hf : ContinuousOn f (Icc 0 T)) (hC : 0 ≤ C)
    (hh : ∀ s ∈ Icc (t/2) t, ‖f s - f t‖ ≤ C*(t-s)^(1/2:ℝ)) :
    ∃ Y, HasDerivWithinAt y Y (Iic t) t ∧ lap p (y t) (Y - f t) := by
  have hy := mild_restrict_right zero_le_one (half_pos ht.1).le (half_lt_self ht.1).le
    (mild_mono hm (Icc_subset_Icc_right ht.2.le))
  obtain ⟨_,hl,hd⟩ := mild_lap_and_deriv_of_holder one_pos (half_lt_self ht.1)
    (by norm_num : (0:ℝ)<1/2) (by norm_num) hC hy
    (hf.mono (Icc_subset_Icc (half_pos ht.1).le ht.2.le)) hh
  simp only [inv_one,one_smul] at hl hd
  exact ⟨_,hd,hl⟩

lemma along_joint {f : JointDomain → X} {u v : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, ContinuousAt f (e,u t,v t)) :
    ContinuousOn (fun s => f (e,u s,v s)) (Icc 0 T) := by
  have hc : ContinuousOn (fun s => (e,u s,v s)) (Icc 0 T) :=
    continuousOn_const.prodMk (hu.prodMk hv)
  exact fun s hx => (hs s hx).comp_continuousWithinAt
    (f := fun s => (e,u s,v s)) (hc s hx)

lemma fast_continuous (hL : 0 < p.L) {u v : ℝ → X}
    (n : ℕ) (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, safe p e (u t) (v t)) :
    ContinuousOn (fun s => F p n e (u s) (v s)) (Icc 0 T) := by
  exact along_joint (f := jointFast p n) (e := e) hu hv
    fun s hx => (contDiffAt_F hL n (hs s hx)).continuousAt

lemma slow_continuous (hL : 0 < p.L) {u v : ℝ → X}
    (n : ℕ) (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, safe p e (u t) (v t)) :
    ContinuousOn (fun s => e • G p n e (u s) (v s)) (Icc 0 T) := by
  have hg := along_joint (f := jointSlow p n) (e := e) hu hv
    fun s hx => (contDiffAt_G hL n (hs s hx)).continuousAt
  exact hg.const_smul e

lemma Entry.fast_holder (h : Entry S J q₀ n e x z r) (ht : t ∈ Ioc 0 r.t)
    {a b : ℝ} (h₁ : ∀ s ∈ Icc (t/2) t, ‖r.u s-r.u t‖ ≤ a*Real.sqrt (t-s))
    (h₂ : ∀ s ∈ Icc (t/2) t, ‖r.v s-r.v t‖ ≤ b*Real.sqrt (t-s)) :
    ∀ s ∈ Icc (t/2) t, ‖F p n e (r.u s) (r.v s) - F p n e (r.u t) (r.v t)‖ ≤
        ip.L_F_e * max a b * (t-s)^(1/2:ℝ) := by
  have he : e ∈ Icc 0 ip.e_safe := ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
  have hF := one_pos.trans_le ip.hL_F_e_ge
  intro s hx
  obtain ⟨hu₁,hv₁⟩ := h.small_fields s ⟨(half_pos ht.1).le.trans hx.1,hx.2.trans ht.2⟩
  obtain ⟨hu₂,hv₂⟩ := h.small_fields t (Ioc_subset_Icc_self ht)
  refine (ip.hF_lip n e he (r.u s) (r.v s) (r.u t) (r.v t) hu₁ hv₁ hu₂ hv₂).trans ?_
  rw [mul_assoc,← Real.sqrt_eq_rpow,max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (max_le_max (h₁ s hx) (h₂ s hx)) hF.le

lemma Entry.fast_velocity (h : Entry S J q₀ n e x z r) (ht : t ∈ Ioc 0 r.t) :
    ∃ Y, HasDerivWithinAt r.u Y (Iic t) t ∧
      lap p (r.u t) (Y - F p n e (r.u t) (r.v t)) := by
  obtain ⟨T,hT,hs,hu,hv⟩ := h.stopped.extend
  have hf := fast_continuous ip.rp.fc.fb.hL n hu.2.1 hv.2.1 hs
  have hg := slow_continuous ip.rp.fc.fb.hL n hu.2.1 hv.2.1 hs
  have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_lt hT⟩
  obtain ⟨a,ha,h₁⟩ := mild_left_holder one_pos ht' hu hf
  obtain ⟨b,hb,h₂⟩ := mild_left_holder h.he.1 ht' hv hg
  have hF := one_pos.trans_le ip.hL_F_e_ge
  exact fast_derivative ht' hu hf (by positivity : 0 ≤ ip.L_F_e * max a b)
    (h.fast_holder ht h₁ h₂)

lemma Entry.slow_velocity (h : Entry S J q₀ n e x z r) (A : OperatorWindow ip)
    (he : e < A.E) (ht : t ∈ Ioc 0 r.t) (ht' : 2 ≤ t) :
    ∃ V, HasDerivWithinAt r.v (e • V) (Iic t) t ∧ proj n V = V ∧
      lap p (r.v t) (V - G p n e (r.u t) (r.v t)) ∧ ‖V‖ ≤ A.V * (1 + (e*t)⁻¹) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  obtain ⟨V,hp,hl,_,hd,_⟩ := coupled_v_strong_deriv ip n h.he.1 (h.he.2.le.trans S.hsafe)
    ht hu hv (fun _ hs => (h.small_fields _ hs).1) (fun _ hs => (h.small_fields _ hs).2)
  have ht₂ := (mul_le_mul_of_nonneg_left ht.2 h.he.1.le).trans h.stopped.time
  exact ⟨V,hd,hp,hl,A.velocity n ⟨h.he.1,he⟩ ht ht' (ht₂.trans
    (mul_le_mul_of_nonneg_left h.hb.2.le (by norm_num))) hu hv h.small_fields hp hl⟩

end FoldExit.Incoming
