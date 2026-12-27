module

public import Solution.Inner.LapMoment

@[expose] public section

/-! # One additional spatial derivative from the Laplacian or the mild equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

structure SpatialBound (p : Model) (v : X) (K : ℝ) : Prop where
  summable : Summable (fun j => q p j * (v j)^2)
  norm : normS p 2 v ≤ K

lemma SpatialBound.heat (h : SpatialBound p v K) : heatBound p v K := by
  have hn := h.norm
  simp only [normS,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at hn
  exact fun _ hd => (norm_heat_sub_self_of_X2 h.summable hd).trans
    (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))

lemma spatial_lap (hl : lap p v w) (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ M) :
    SpatialBound p v (2*C+M) := by
  have hs := ((summable_sq v).mul_left (2:ℝ)).add (summable_sq w)
  have hb (j : ℕ) : q p j * (v j)^2 ≤ 2 * (v j)^2 + (w j)^2 := by
    rw [hl j,mul_pow,neg_sq,q]
    have ht : 1 + μ p j ≤ 2 + μ p j ^ 2 := by nlinarith only [sq_nonneg (μ p j-1/2)]
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring)
  have h := Summable.of_nonneg_of_le (fun j => mul_nonneg (q_pos p j).le (sq_nonneg _)) hb hs
  refine ⟨h,?_⟩
  simp only [normS,show (2:ℝ)-1=1 by norm_num,Real.rpow_one]
  have hC := (norm_nonneg v).trans hv
  have hM := (norm_nonneg w).trans hw
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(h.tsum_le_tsum hb hs).trans ?_⟩
  rw [Summable.tsum_add ((summable_sq v).mul_left (2:ℝ)) (summable_sq w),
    tsum_mul_left,← norm_sq_eq_tsum,← norm_sq_eq_tsum]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,
    pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg C,mul_nonneg hC hM]

def fastMax (ip : IncomingParams p) := fastSize ip + ip.C_Fe*ip.e_safe

lemma fastMax_pos (ip : IncomingParams p) : 0 < fastMax ip :=
  add_pos (fastSize_pos ip) (mul_pos ip.hC_Fe_pos ip.he_safe_pos)

lemma fastMax_bound (ip : IncomingParams p) (n : ℕ) (he : e ∈ Icc 0 ip.e_safe)
    (hu : ‖w‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) : ‖F p n e w v‖ ≤ fastMax ip := by
  have hz : ‖(0:X)‖ < ip.R_inc := by rw [norm_zero]; exact ip.hR_inc_pos
  have hf := ip.hF_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ w v 0 0 hu hv hz hz
  rw [sub_zero,sub_zero] at hf
  have hn : ‖F p n 0 0 0‖ ≤ ‖F p 0 0 0 0‖ := by
    rw [show F p n 0 0 0 = proj n (F p 0 0 0 0) by simp only [F,proj_zero]]
    exact norm_proj_le _ _
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left (max_le hu.le hv.le)
    (zero_le_one.trans ip.hL_F_e_ge))
  have h₂ := (ip.hF_e_lip n e he w v hu hv).trans
    (mul_le_mul_of_nonneg_left he.2 ip.hC_Fe_pos.le)
  unfold fastMax fastSize
  linarith only [h₁,h₂,hn,norm_sub_norm_le (F p n e w v) (F p n 0 w v),
    norm_sub_norm_le (F p n 0 w v) (F p n 0 0 0)]

end FoldExit.Inner
