module

public import Solution.Incoming.LagBarrier
public import Solution.Incoming.LagSlow
public import Solution.Incoming.LagDynamics

public section

/-! # Closing the slow bootstrap in the overlap region (Section 4.2) -/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-- If a bound by δr improves to a logarithmic bound on each prefix,
the logarithmic bound holds up to and including the endpoint. -/
lemma slow_bootstrap {E : ℝ → ℝ} {e s t T M δ P : ℝ}
    (hst : s ≤ t) (he : 0 < e) (hM : 1 ≤ M) (ht : M * η e ^ 2 ≤ T - e*t)
    (hs : T - e*s ≤ 1) (hP : 0 ≤ P) (hgap : 2*P < M * δ)
    (hE : ContinuousOn E (Icc s t)) (hinit : E s ≤ P * e)
    (himprove : ∀ y ∈ Icc s t, (∀ x ∈ Icc s y, E x ≤ δ * (T - e*x)) →
      E y ≤ P * e * (1 + |Real.log (T - e*y)|)) :
    ∀ y ∈ Icc s t, E y < δ * (T - e*y) ∧ E y ≤ P * e * (1 + |Real.log (T - e*y)|) := by
  have hstrict : ∀ y ∈ Icc s t, P * e * (1 + |Real.log (T - e*y)|) < δ * (T - e*y) := by
    intro y hy
    have hr := ht.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 he.le) T)
    have hr1 := (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.1 he.le) T).trans hs
    have h := overlap_log he hM hr hr1
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans hM)
    calc
      _ = P * (M * (e * (1 + |Real.log (T - e*y)|))) := by ring
      _ ≤ P * (2 * (T - e*y)) := mul_le_mul_of_nonneg_left h hP
      _ = 2*P * (T - e*y) := by ring
      _ < _ := by rw [← mul_assoc M]; exact mul_lt_mul_of_pos_right hgap (overlap_scale he hM hr).1
  have hs' : E s - δ * (T - e*s) < 0 := by
    have h := hstrict s (left_mem_Icc.mpr hst)
    exact sub_neg.mpr ((hinit.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (abs_nonneg _)))).trans_lt h)
  have hstay : ∀ y ∈ Icc s t, E y < δ * (T - e*y) := by
    intro y hy
    by_contra! hbad
    have hc : ContinuousOn (fun x => E x - δ * (T - e*x)) (Icc s y) :=
      (hE.mono (Icc_subset_Icc_right hy.2)).sub (by fun_prop)
    obtain ⟨z, hz, heq, hprev⟩ := first_level hy.1 hc hs' (sub_nonneg.mpr hbad)
    have hzt : z ∈ Icc s t := ⟨hz.1.le, hz.2.trans hy.2⟩
    have hle : ∀ x ∈ Icc s z, E x ≤ δ * (T - e*x) := by
      intro x hx
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact (sub_eq_zero.mp heq).le
      exact (sub_neg.mp (hprev x ⟨hx.1, hlt⟩)).le
    exact (sub_eq_zero.mp heq).not_lt ((himprove z hzt hle).trans_lt (hstrict z hzt))
  exact fun y hy => ⟨hstay y hy, himprove y hy fun x hx => (hstay x ⟨hx.1, hx.2.trans hy.2⟩).le⟩

/-- Transfer a bound for the distance of the slow fields to positivity
of the current height and control of the current lower root. -/
lemma perturbed_lower {p : Model} (ip : IncomingParams p) (n : ℕ)
    {v w : X} {δ r R : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : proj n v = v) (hv : ‖v‖ < ip.R_inc)
    (hδ : (1 + 2 * ip.rp.fc.fb.C_z) * δ ≤ 1/8)
    (hδ' : Real.sqrt ((12/5 : ℝ) * (1 + 2*ip.rp.fc.fb.C_z)) * Real.sqrt δ ≤ R/2)
    (hd : ‖v - w‖ ≤ δ * r) :
    let g := buildChart ip.rp.fc n
    onLower p n g w → r/4 ≤ g.height w → |g.low w| < R/2 →
    onLower p n g v ∧ r/8 ≤ g.height v ∧ |g.low v| < R := by
  intro g hon hH hl
  have hvV := hv.trans_le ip.hR_inc_le_V
  have hvZ := ((norm_Q_le v).trans_lt hv).trans_le ip.hR_inc_le_Z
  have h := height_lip ip.rp.fc n (hvZ.trans_le ip.rp.hZ_red_le_Zc) hon.1.2.2
  have hdiff : |g.height v - g.height w| ≤ r / 8 := by
    refine h.trans ((mul_le_mul_of_nonneg_left hd (by have := ip.rp.fc.fb.hC_z_pos; positivity)).trans ?_)
    rw [← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hδ hr.le]
  have hHv : r / 8 ≤ g.height v := by linarith only [hH, (abs_le.mp hdiff).1]
  have hvon := (onLower_of_height_nonneg ip.rp n hp hvV hvZ ((by positivity : 0 ≤ r/8).trans hHv)).1
  refine ⟨hvon, hHv, ?_⟩
  have hδ0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) hr
  have hle := hd.trans (mul_le_of_le_one_right hδ0 hr1)
  have hclose : |g.low v - g.low w| ≤ R/2 :=
    (low_holder_half ip.rp.fc n hvon hon).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)).trans hδ')
  have ht := abs_add_le (g.low v - g.low w) (g.low w)
  rw [sub_add_cancel] at ht
  linarith only [hl, ht, hclose]

end FoldExit.Incoming
