module

public import Solution.Incoming.HeatGronwall

@[expose] public section

/-! # The three outer errors after subtracting the linearized slow equation -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {n : ℕ} {u v w : X} {e k N H : ℝ}

def defectCost (A : OperatorWindow ip) (e k N H : ℝ) :=
  e⁻¹ * (A.Gbound*N^2 + ip.M_d1g * H + A.remainder*k^3*N^2) + A.Klip*k^4*N

lemma defectCost_nonneg (A : OperatorWindow ip) (he : 0 < e) (hk : 0 ≤ k)
    (hN : 0 ≤ N) (hH : 0 ≤ H) : 0 ≤ defectCost A e k N H := by
  have := A.hG
  have := ip.hM_d1g_nn
  have := A.remainder_nonneg
  have := A.Klip_nonneg
  unfold defectCost
  positivity

private lemma defect_eq (he : 0 < e) (D : X →L[ℝ] X) (a b c y i j P : X) :
    e⁻¹ • (a-c) - (D P + j) - D (e⁻¹ • y - P) =
      e⁻¹ • ((a-b-e • i)+(b-c-D y)) + (i-j) := by
  simp only [map_sub,map_smul,smul_add,smul_sub,inv_smul_smul₀ he.ne']
  abel

lemma outer_defect (A : OperatorWindow ip) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (he : 0 < e) (he' : e < ip.R_inc) (hu : ‖u‖ < ip.R_inc)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, RootRegion ip n k (along w v t))
    (hv : ∃ d, lap p v d) (hw : ∃ d, lap p w d)
    (hN : max e ‖u-(buildChart ip.rp.fc n).lower v‖ ≤ N)
    (hD : ‖v-w‖ ≤ N) (hH : spatial p 0 (outerError ip n e u v) ≤ H) (P : X) :
    let g := buildChart ip.rp.fc n
    let D := fderiv ℝ (slow p n g) w
    spatial p 0 (e⁻¹ • (G p n e u v - slow p n g w) - (D P + incomingK ip.rp.fc n w) -
      D (e⁻¹ • (v-w) - P)) ≤ defectCost A e k N H := by
  intro g D
  have h₀ := hseg 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hseg 1 (right_mem_Icc.mpr zero_le_one)
  rw [along_zero] at h₀
  rw [along_one] at h₁
  have hk := h₁.pos
  have ht := (slow_taylor A hc hseg).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hD 2)
    (mul_nonneg A.remainder_nonneg (by positivity)))
  have hs := (h₁.slow_residual A he he' hu hN).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hH ip.hM_d1g_nn))
  have hl := (h₁.K_lip h₀ A hv hw).trans (mul_le_mul_of_nonneg_left hD
    (mul_nonneg A.Klip_nonneg (by positivity)))
  rw [defect_eq he D _ (slow p n g v) _ _ (incomingK ip.rp.fc n v)]
  refine (energy_triangle p _ _).trans (add_le_add ?_ ((energy_le _ _).trans hl))
  rw [energy_smul,abs_of_pos (inv_pos.mpr he)]
  exact mul_le_mul_of_nonneg_left ((energy_triangle p _ _).trans
    (add_le_add hs ((energy_le _ _).trans ht))) (inv_pos.mpr he).le

end FoldExit.Incoming
