module

public import Solution.Incoming.TangentInverse
public import Solution.Incoming.LagScales

public section

/-! # Scalar and vector remainders in the incoming pole -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma pole_quotient {k ν r a b c A B : ℝ}
    (hk : 1 ≤ 4*k) (hν : 0 < ν) (hr : 0 < r) (hc : 0 < c)
    (ha : c * Real.sqrt r ≤ a)
    (ha' : |a - 2 * Real.sqrt (k*ν*r)| ≤ A*r)
    (hb : |b - Real.sqrt (ν/k) / (2*Real.sqrt r)| ≤ B) :
    |b / (-a) + 1 / (4*k*r)| ≤ ((A+B)/c) / Real.sqrt r := by
  have hk0 : 0 < k := by linarith only [hk]
  have hs := Real.sqrt_pos.mpr hr
  have h0 := (mul_pos hc hs).trans_le ha
  have hid : 2 * Real.sqrt (k*ν*r) / (4*k*r) =
      Real.sqrt (ν/k) / (2*Real.sqrt r) := by
    rw [Real.sqrt_mul (mul_pos hk0 hν).le,Real.sqrt_mul hk0.le,Real.sqrt_div hν.le]
    have := Real.sqrt_pos.mpr hk0
    field_simp
    simp only [Real.sq_sqrt hk0.le,Real.sq_sqrt hr.le]
    ring
  have hd : |a/(4*k*r) - Real.sqrt (ν/k) / (2*Real.sqrt r)| ≤ A := by
    rw [← hid,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*k*r)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hr (le_mul_of_one_le_left hr.le hk)).trans
      ((div_le_iff₀ hr).mpr ha')
  have hh : |a/(4*k*r) - b| ≤ A+B := by
    rw [abs_sub_comm b] at hb
    exact (abs_sub_le _ _ _).trans (add_le_add hd hb)
  rw [show b/(-a) + 1/(4*k*r) = (a/(4*k*r) - b)/a by field_simp; ring,
    abs_div,abs_of_pos h0,div_div]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hs) ha).trans
    (div_le_div_of_nonneg_right hh (mul_pos hc hs).le)

lemma MovingRoot.pole {p : Model} {ip : IncomingParams p} {n : ℕ} {z : Contact}
    {J : LagRates} {r : ℝ} {v V : X}
    (hm : MovingRoot ip n z J r 0 ((buildChart ip.rp.fc n).lower v) v)
    (hk : 1 ≤ 4 * κ p n (buildChart ip.rp.fc n) z)
    (hν : 0 < ν p n (buildChart ip.rp.fc n) z) (hr : 0 < r)
    (heq : z.path (z.T-r) = v) (hp : proj n V = V)
    (hl : lap p v (V - slow p n (buildChart ip.rp.fc n) v)) :
    let g := buildChart ip.rp.fc n
    let A := deriv (fun s => speed p n g s v) (g.low v)
    |fderiv ℝ g.low v V / A + 1 / (4*κ p n g z*r)| ≤
      ((J.A+J.B)/J.c) / Real.sqrt r := by
  intro g A
  have ha := hm.linear
  have hb := (hm.drift V hp hl).2
  simp only [heq,sub_self,norm_zero,zero_div,add_zero,mul_one] at ha hb
  simpa only [damping,neg_neg] using pole_quotient hk hν hr J.hc hm.gap ha hb

/-- The fourth error comes from replacing the derivative of the slow
source at the moving equilibrium by its value at contact. -/
lemma source_pole_bound {k r d E D L H M : ℝ} {R U y q : X} {G : X →L[ℝ] X}
    (hr : 0 < r) (hr1 : r ≤ 1) (hk : 1 ≤ 4*k)
    (hR : ‖R‖ ≤ E / Real.sqrt r) (hU : ‖U‖ ≤ 5/4)
    (hd : |d + 1/(4*k*r)| ≤ D / Real.sqrt r)
    (hG : ‖G‖ ≤ L) (hy : ‖y‖ ≤ H)
    (hq : ‖G U - q‖ ≤ M * Real.sqrt r) :
    ‖G (R + d • U) + y + r⁻¹ • ((4*k)⁻¹ • q)‖ ≤
      (L * (E + D * (5/4)) + H + M) / Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  have hk0 : 0 < k := by linarith only [hk]
  have hL := (norm_nonneg _).trans hG
  have hD := (abs_nonneg _).trans hd
  let a := 1/(4*k*r)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hmain : ‖G (R + (d+a) • U)‖ ≤ L * ((E + D*(5/4))/Real.sqrt r) := by
    refine (G.le_opNorm _).trans (mul_le_mul hG ?_ (norm_nonneg _) hL)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,add_div,mul_div_right_comm D]
    exact add_le_add hR (mul_le_mul hd hU (norm_nonneg _) hD)
  have herr : ‖a • (q - G U)‖ ≤ M / Real.sqrt r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,norm_sub_rev]
    have hh : a ≤ 1/r := div_le_div_of_nonneg_left one_pos.le hr
      (le_mul_of_one_le_left hr.le hk)
    refine (mul_le_mul hh hq (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hr.le,mul_comm]
  have heq : G (R + d • U) + y + r⁻¹ • ((4*k)⁻¹ • q) =
      G (R + (d+a) • U) + y + a • (q - G U) := by
    rw [smul_smul,show r⁻¹ * (4*k)⁻¹ = a by dsimp only [a]; rw [one_div,mul_inv_rev (4*k) r]]
    rw [map_add,map_smul,map_add,map_smul,add_smul,smul_sub]
    abel
  rw [heq,add_div,add_div,mul_div_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ herr)
  exact (norm_add_le _ _).trans (add_le_add hmain
    (hy.trans (le_div_self ((norm_nonneg _).trans hy) hs (Real.sqrt_le_one.mpr hr1))))

end FoldExit.Incoming
