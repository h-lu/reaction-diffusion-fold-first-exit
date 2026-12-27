module

public import Solution.Incoming.LagBarrier

public section

/-! # Leading coefficient of the incoming lag

Subtract the quasi-static displacement −ε/(4κr) at the actual moving
root. The derivative of the correction costs ε²/(4κr²). The main
root-drift term cancels with the linearization, uniformly in rank.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming

private lemma lag_balance {k ν r e : ℝ} (hk : 0 < k) (hν : 0 < ν) (hr : 0 < r) :
    2 * Real.sqrt (k * ν * r) * (e / (4*k*r)) =
    e * (Real.sqrt (ν/k) / (2 * Real.sqrt r)) := by
  rw [Real.sqrt_mul (mul_pos hk hν).le, Real.sqrt_mul hk.le, Real.sqrt_div hν.le]
  have hsk := Real.sqrt_pos.mpr hk
  have hsr := Real.sqrt_pos.mpr hr
  field_simp
  simp only [Real.sq_sqrt hk.le, Real.sq_sqrt hr.le]
  ring

private lemma drift_remainders {r e P W δ w : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 < e) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hδ : δ ≤ P * e * (1 + |Real.log r|)) (hw : w ≤ W * e / r) :
    (r + δ / Real.sqrt r) / r ≤ (1 + 2*P) * (1 + e/r^2) ∧
    1 + δ / r ^ (3/2 : ℝ) + (w + e) / Real.sqrt r ≤ (2 + 2*P + W) * (1 + e/r^2) := by
  have hs := Real.sqrt_pos.mpr hr
  have h1 : δ * Real.sqrt r ≤ 2 * P * e := by
    refine (mul_le_mul_of_nonneg_right hδ hs.le).trans ?_
    calc
      _ = P * e * (Real.sqrt r * (1 + |Real.log r|)) := by ring
      _ ≤ P * e * 2 := mul_le_mul_of_nonneg_left (sqrt_log_bound hr hr1) (by positivity)
      _ = _ := by ring
  have hr32 : r ^ (3/2 : ℝ) = Real.sqrt r * r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hr.le (by norm_num)]; norm_num
  have h2 : δ / (Real.sqrt r * r) ≤ 2 * P * (e / r^2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (δ * Real.sqrt r) * (Real.sqrt r * r) := by
        rw [show δ * Real.sqrt r * (Real.sqrt r * r) = δ * Real.sqrt r ^ 2 * r by ring,
          Real.sq_sqrt hr.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (w + e) / Real.sqrt r ≤ (W+1) * (e/r^2) := by
    have hwe : w + e ≤ (W+1) * e / r := by
      have he1 : e ≤ e / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right he.le hr1)
      rw [add_mul, one_mul, add_div]; exact add_le_add hw he1
    have hrs : r ≤ Real.sqrt r := by
      calc
        _ = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm
        _ ≤ _ := mul_le_of_le_one_left hs.le (Real.sqrt_le_one.mpr hr1)
    refine (div_le_div_of_nonneg_right hwe hs.le).trans ?_
    rw [div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hrs hr.le)
  have he2 : 0 ≤ e/r^2 := by positivity
  constructor
  · rw [add_div, div_self hr.ne', div_div]
    linarith only [h2, he2, hP]
  · rw [hr32]
    linarith only [h2, h3, hW, hP, he2]

/-- Pointwise form of the cancellation in Step 2. The bounds on `a` and
`b` are for the damping and the derivative of the lower selector. -/
lemma corrected_forcing {k ν e r a b d ξ δ w C K P W A B : ℝ}
    (hk : 1 ≤ 4 * k) (hν : 0 < ν) (he : 0 < e) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hξ : |ξ| ≤ K * e / r)
    (hδ : δ ≤ P * e * (1 + |Real.log r|)) (hw : w ≤ W * e / r)
    (ha : |a - 2 * Real.sqrt (k * ν * r)| ≤ A * (r + δ / Real.sqrt r))
    (hb : |b - Real.sqrt (ν/k) / (2 * Real.sqrt r)| ≤
      B * (1 + δ / r ^ (3/2 : ℝ) + (w + e) / Real.sqrt r))
    (hd : |d + a * ξ + e * b| ≤ C * (ξ ^ 2 + e)) :
    |(d + e ^ 2 / (4*k*r^2)) + a * (ξ + e / (4*k*r))| ≤
      (C * (K^2 + 1) + 1 + A*(1 + 2*P) + B*(2 + 2*P + W)) * (e + e^2 / r^2) := by
  have hk0 : 0 < k := by linarith only [hk]
  obtain ⟨ha', hb'⟩ := drift_remainders hr hr1 he hP hW hδ hw
  let D := e + e^2 / r^2
  have hsplit : D = e * (1 + e/r^2) := by dsimp only [D]; ring
  have hterm₁ : |d + a * ξ + e * b| ≤ C * (K^2 + 1) * D := by
    have hsq := pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    rw [sq_abs, div_pow, mul_pow, mul_div_assoc] at hsq
    rw [mul_assoc C]
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ hC)
    dsimp only [D]
    linarith only [hsq, mul_nonneg (sq_nonneg K) he.le, show 0 ≤ e^2 / r^2 by positivity]
  have hterm₂ : |e ^ 2 / (4*k*r^2)| ≤ D := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) hk)).trans (le_add_of_nonneg_left he.le)
  have hterm₃ : |(a - 2 * Real.sqrt (k * ν * r)) * (e / (4*k*r))| ≤ A*(1 + 2*P)*D := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e / (4*k*r))]
    calc
      _ ≤ A * (r + δ / Real.sqrt r) * (e / r) :=
        mul_le_mul ha (div_le_div_of_nonneg_left he.le hr (le_mul_of_one_le_left hr.le hk))
          (by positivity) ((abs_nonneg _).trans ha)
      _ = A * e * ((r + δ / Real.sqrt r) / r) := by ring
      _ ≤ A * e * ((1 + 2*P) * (1 + e/r^2)) := mul_le_mul_of_nonneg_left ha' (by positivity)
      _ = _ := by rw [hsplit]; ring
  have hterm₄ : |e * (b - Real.sqrt (ν/k) / (2 * Real.sqrt r))| ≤ B*(2 + 2*P + W)*D := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hb' hB)) he.le).trans_eq
      (by rw [hsplit]; ring)
  have hsplit' : (d + e ^ 2 / (4*k*r^2)) + a * (ξ + e / (4*k*r)) =
      (d + a*ξ + e*b) + e^2 / (4*k*r^2) +
      (a - 2 * Real.sqrt (k*ν*r)) * (e / (4*k*r)) -
      e * (b - Real.sqrt (ν/k) / (2 * Real.sqrt r)) := by
    rw [sub_mul a, lag_balance hk0 hν hr]; ring
  rw [hsplit']
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hterm₁ hterm₂)) hterm₃)) hterm₄).trans_eq ?_
  dsimp only [D]; ring

/-- A stable linear equation with source of size ε+ε²/r². Freezing the
terminal value of the barrier gives the same bound as convolution with the
exponential propagator. -/
theorem stable_lag_bound {z : ℝ → ℝ} {s t T e c C K : ℝ}
    (hst : s ≤ t) (he : 0 < e) (hr : 0 < T - e*t) (hc : 0 < c)
    (hC : 0 ≤ C) (hK : C < c*K)
    (hz : ContinuousOn z (Icc s t))
    (hinit : |z s| < K * ((e + e^2 / (T - e*t)^2) / Real.sqrt (T - e*t)))
    (hode : ∀ x ∈ Ioc s t, let r := T - e*x
      ∃ d a : ℝ, HasDerivWithinAt z d (Iic x) x ∧ c * Real.sqrt r ≤ a ∧
        |d + a * z x| ≤ C * (e + e^2/r^2)) :
    |z t| ≤ K * (e / Real.sqrt (T - e*t) + e^2 / (T - e*t) ^ (5/2 : ℝ)) := by
  have hpow : (T - e*t) ^ (5/2 : ℝ) = (T - e*t)^2 * Real.sqrt (T - e*t) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (T - e*t) 2, ← Real.rpow_add hr]; norm_num
  rw [hpow, ← div_div, ← add_div]
  refine (abs_barrier hst hz hinit ?_).le
  intro x hx hB
  obtain ⟨d, a, hd, ha, herr⟩ := hode x hx
  have hrx := sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 he.le) T
  have hsr := Real.sqrt_pos.mpr hr
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg e) (sq_pos_of_pos hr)
    (pow_le_pow_left₀ hr.le hrx 2)
  have hax := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrx) hc.le).trans ha
  let D := e + e^2 / (T - e*t)^2
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨d, a, hd, herr.trans_lt ?_⟩
  calc
    _ ≤ C * D := mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hC
    _ < c*K*D := mul_lt_mul_of_pos_right hK hD
    _ = c * Real.sqrt (T - e*t) * (K * (D / Real.sqrt (T - e*t))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hax ((abs_nonneg _).trans_eq hB)

lemma lag_correction_deriv {ξ : ℝ → ℝ} {x T e k d : ℝ}
    (hk : 0 < k) (hr : 0 < T - e*x) (hd : HasDerivWithinAt ξ d (Iic x) x) :
    HasDerivWithinAt (fun y => ξ y + e / (4*k*(T - e*y)))
      (d + e^2 / (4*k*(T - e*x)^2)) (Iic x) x := by
  have hden := ((((hasDerivAt_id' x).const_mul e).const_sub T).const_mul (4*k))
  have hv : HasDerivAt (fun y => e / (4*k*(T - e*y))) (e^2 / (4*k*(T - e*x)^2)) x := by
    refine ((hasDerivAt_const x e).div hden (by dsimp; positivity)).congr_deriv ?_
    field_simp; ring
  exact hd.add hv.hasDerivWithinAt

end FoldExit.Incoming
