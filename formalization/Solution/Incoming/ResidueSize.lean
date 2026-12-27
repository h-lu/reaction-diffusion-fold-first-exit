module

public import Solution.Incoming.UniformSlope

@[expose] public section

/-! # A common bound on the contact residue with one extra spatial derivative -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ : ℝ} {z : Contact}

lemma UniformPath.terminal (u : UniformPath ip b M) (h : ReducedWindow ip D n b c σ z w)
    (hb : 0 < b) : ‖z.V‖ ≤ M := by
  obtain ⟨V,_,hl,_,hv⟩ := ((u.near h).2 z.T
    (right_mem_Icc.mpr (by linarith only [hb,h.lo]))).2
  have heq : z.V = V := by
    have h₁ := h.red.2.2.2.2.2.2.1
    have h₂ : z.V - slow p n (buildChart ip.rp.fc n) z.v =
        V - slow p n (buildChart ip.rp.fc n) z.v := by
      ext j
      exact (h₁ j).trans (hl j).symm
    exact sub_left_inj.mp h₂
  rwa [heq]

def fastSize (ip : IncomingParams p) := ip.L_F_e * ip.R_inc + ‖F p 0 0 0 0‖

lemma fastSize_pos (ip : IncomingParams p) : 0 < fastSize ip := by
  have := ip.hR_inc_pos
  have := one_pos.trans_le ip.hL_F_e_ge
  unfold fastSize
  positivity

lemma RootField.fast_size (h : RootField ip n v) :
    ‖F p n 0 ((buildChart ip.rp.fc n).lower v) v‖ ≤ fastSize ip := by
  have hz : ‖(0:X)‖ < ip.R_inc := by rw [norm_zero]; exact ip.hR_inc_pos
  have hf := ip.hF_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ 0 0 h.graph h.small hz hz
  rw [sub_zero,sub_zero] at hf
  have hn : ‖F p n 0 0 0‖ ≤ ‖F p 0 0 0 0‖ := by
    rw [show F p n 0 0 0 = proj n (F p 0 0 0 0) by simp only [F,proj_zero]]
    exact norm_proj_le _ _
  exact (norm_le_norm_sub_add _ (F p n 0 0 0)).trans (add_le_add (hf.trans
    (mul_le_mul_of_nonneg_left (max_le h.graph.le h.small.le)
      (zero_le_one.trans ip.hL_F_e_ge))) hn)

def sobolevSize (p : Model) :=
  Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)

def psiPolynomial (ip : IncomingParams p) (u y d : ℝ) :=
  let C := sobolevSize p
  let K := ip.M_d1g_2*(C*u)^2*(C*y) + ip.M_d1g_1*u*(C*y) +
    2*ip.M_d1g_1*(C*u)*(C*d) + ip.M_d1g*d
  2 * (ip.M_d1g*y)^2 + 2*K^2

lemma psiPolynomial_mono (ip : IncomingParams p) {u u' y y' d d' : ℝ}
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hd : 0 ≤ d) (hu' : u ≤ u') (hy' : y ≤ y') (hd' : d ≤ d') :
    psiPolynomial ip u y d ≤ psiPolynomial ip u' y' d' := by
  have hC : 0 ≤ sobolevSize p := by
    have := mu_nonneg p 1
    unfold sobolevSize
    positivity
  have := ip.hM_d1g_nn
  have := ip.hM_d1g_1_nn
  have := ip.hM_d1g_2_nn
  have := hu.trans hu'
  have := hy.trans hy'
  have := hd.trans hd'
  dsimp only [psiPolynomial]
  gcongr

def psiSize (A : OperatorWindow ip) (M : ℝ) :=
  Real.sqrt (psiPolynomial ip (fastSize ip + (M + slowSize ip)) (5/4) (A.Fbound*(5/4)))

end FoldExit.Incoming
