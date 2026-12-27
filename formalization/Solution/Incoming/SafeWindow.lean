module

public import Solution.Incoming.Entrance
public import Solution.Incoming.StripHelpers

@[expose] public section

/-! # Uniform bounds up to the section or the continuation cutoff

The cutoff is in slow time. The fluctuation bounds and the scalar
comparison on the left give a uniform ball for the whole physical run.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma small_radius {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f 0) (ha : f 0 < a) :
    ∃ d > (0:ℝ), ∀ x ∈ Icc 0 d, f x < a := by
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp (hf.eventually (gt_mem_nhds ha))
  refine ⟨r/2,half_pos hr,fun x hx => hin ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hr)

lemma reaction_left {p : Model} (ha : admissible p) :
    ∃ d > (0:ℝ), ∀ b ∈ Ioo 0 d, ∀ y ∈ Icc (-b) b, 2*b ≤ p.f (-(2*Real.sqrt b),y,0) := by
  obtain ⟨C,hC,hH⟩ := ha.2.2
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp hH
  obtain ⟨d,hd,hsize⟩ := small_radius (a := min r 1)
    (f := fun t => max (2*Real.sqrt t) (max t (C * (10*Real.sqrt t + t))))
    (by fun_prop) (by simpa using hr)
  refine ⟨d,hd,?_⟩
  intro b hb y hy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (hsize b ⟨hb.1.le,hb.2.le⟩)
  have hy' : |y| ≤ b := abs_le.mpr hy
  have hsb := Real.sqrt_pos.mpr hb.1
  have hx : (-(2*Real.sqrt b), y, (0:ℝ)) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
      Real.norm_eq_abs,norm_zero,abs_neg,abs_of_pos (by positivity)]
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) h1)
      (max_lt (hy'.trans_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt h1))) hr)
  have h := (hin hx).2 le_rfl
  change |p.H (-(2*Real.sqrt b),y,0)| ≤ C * (0 + |-(2*Real.sqrt b)*y| + y^2 +
    |-(2*Real.sqrt b)|^3) at h
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 2*Real.sqrt b),zero_add] at h
  have h3 : C*(10*Real.sqrt b + b) < 1 :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt h2)
  have h4 : |p.H (-(2*Real.sqrt b),y,0)| ≤ b := by
    calc
      _ ≤ C * (2*Real.sqrt b*b + b^2 + (2*Real.sqrt b)^3) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add_left
          (add_le_add (mul_le_mul_of_nonneg_left hy' (by positivity : (0:ℝ) ≤ 2*Real.sqrt b))
            (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy' 2)) _) hC.le)
      _ = C * (10*Real.sqrt b + b)*b := by
        rw [show (2*Real.sqrt b)^3 = 8*Real.sqrt b*(Real.sqrt b)^2 by ring,
          Real.sq_sqrt hb.1.le]; ring
      _ ≤ b := mul_le_of_le_one_left hb.1.le h3.le
  change 2*b ≤ (-(2*Real.sqrt b))^2 - y + p.H (-(2*Real.sqrt b),y,0)
  rw [neg_sq,mul_pow,Real.sq_sqrt hb.1.le]
  linarith only [(abs_le.mp h4).1,hy.2]

def slowFluct {p : Model} (ip : IncomingParams p) (e : ℝ) (u v : X) : ℝ :=
  let γ := μ p 1 / 2
  let K := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
  Real.exp (K * (2*ip.rp.b_max)) * (‖Q v‖ + (ip.L_G_e / γ) * e * ‖Q u‖)

def fastFluct {p : Model} (ip : IncomingParams p) (e : ℝ) (u v : X) : ℝ :=
  ‖Q u‖ + ip.L_F_e / (μ p 1 / 2) * slowFluct ip e u v

lemma small_fluct_radius {p : Model} (ip : IncomingParams p) {a : ℝ} (ha : 0 < a) :
    ∃ d > (0:ℝ), ∀ {u v : X} {e : ℝ}, e ∈ Icc 0 1 → ‖Q u‖ ≤ d → ‖Q v‖ ≤ d →
      fastFluct ip e u v < a ∧ slowFluct ip e u v < a := by
  let γ := μ p 1 / 2
  let K := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
  let P := Real.exp (K * (2*ip.rp.b_max))
  let V := fun d : ℝ => P*(d + ip.L_G_e / γ*d)
  have hγ := half_pos (mu_pos ip.rp.fc.fb.hL one_pos)
  have hF := zero_le_one.trans ip.hL_F_e_ge
  have hG := zero_le_one.trans ip.hL_G_e_ge
  obtain ⟨d,hd,h⟩ := small_radius (a := a)
    (f := fun d => max (d + ip.L_F_e / γ * V d) (V d)) (by unfold V; fun_prop)
    (by simpa [V] using ha)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (h d ⟨hd.le,le_rfl⟩)
  refine ⟨d,hd,?_⟩
  intro u v e he hu hv
  have h3 : slowFluct ip e u v ≤ V d := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply add_le_add hv
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) he.2).trans hu) (div_nonneg hG hγ.le)
  exact ⟨(add_le_add hu (mul_le_mul_of_nonneg_left h3 (div_nonneg hF hγ.le))).trans_lt h1,
    h3.trans_lt h2⟩

lemma safe_fluctuation {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) (hTe : e*T ≤ 2*ip.rp.b_max)
    {u₀ v₀ : X} {u v : ℝ → X}
    (hu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc ∧ ‖v t‖ < ip.R_inc) :
    ∀ t ∈ Icc 0 T, ‖Q (u t)‖ ≤ fastFluct ip e u₀ v₀ ∧ ‖Q (v t)‖ ≤ slowFluct ip e u₀ v₀ := by
  intro t ht
  have h := fluct_bounds ip n he hT hTe hu hv (fun x hx => (hbd x hx).1)
    (fun x hx => (hbd x hx).2)
  let γ := μ p 1 / 2
  let V := slowFluct ip e u₀ v₀
  have hγ : 0 < γ := half_pos (mu_pos ip.rp.fc.fb.hL one_pos)
  have hV : 0 ≤ V := (norm_nonneg _).trans (h t ht).2
  have hconv : ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ‖Q (v s)‖ ≤ V / γ := by
    have hc : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 t) :=
      ((QCLM.continuous.comp_continuousOn (hv.2.1.mono (Icc_subset_Icc_right ht.2))).norm).congr
        fun s _ => by simp [QCLM_eq_Q]
    have hex : Continuous (fun s => Real.exp (-γ * (t-s))) := by fun_prop
    refine (intervalIntegral.integral_mono_on ht.1
      ((hex.continuousOn.mul hc).intervalIntegrable_of_Icc ht.1)
      ((hex.mul (continuous_const (y := V))).intervalIntegrable _ _) fun s hs =>
        mul_le_mul_of_nonneg_left (h s ⟨hs.1,hs.2.trans ht.2⟩).2 (Real.exp_pos _).le).trans ?_
    have heq := intervalIntegral.integral_comp_sub_left (fun r => Real.exp (-γ*r)) t (a := 0) (b := t)
    rw [sub_self,sub_zero] at heq
    change (∫ s in (0:ℝ)..t, Real.exp (-γ * (t-s)) * V) ≤ V / γ
    rw [intervalIntegral.integral_mul_const,heq]
    exact (mul_le_mul_of_nonneg_right (int_exp_neg_le hγ) hV).trans_eq (by ring)
  have h1 : Real.exp (-γ*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht.1)
  refine ⟨(h t ht).1.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1) ?_), (h t ht).2⟩
  exact (mul_le_mul_of_nonneg_left hconv (zero_le_one.trans ip.hL_F_e_ge)).trans_eq
    (by change ip.L_F_e * (V/γ) = ip.L_F_e / γ * V; ring)

end FoldExit.Incoming
