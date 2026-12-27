module

public import Solution.Incoming.FrozenMemory
public import Solution.Incoming.FirstVariation
public import Solution.Incoming.LogarithmicLimit
public import Solution.Incoming.PsiX2

@[expose] public section

/-! # Contact residue and reconstruction of the finite part -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {D : LagBall ip} {n : ℕ}
    {b c σ : ℝ} {z : Contact} {w : X}

lemma ReducedWindow.psi_summable (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    Summable fun j : ℕ => q p j * (psi p n (buildChart ip.rp.fc n) z j)^2 := by
  let fc := ip.rp.fc
  let g := buildChart fc n
  have ht := right_mem_Icc.mpr h.red.1.le
  have hv := h.red.2.2.1 _ ht
  have hh := h.red.2.2.2.2.2.1
  have heq : g.low z.v = critical g z := hv.2.2.2.2.2.1 hh
  have hsp : speed p n g (critical g z) z.v = 0 := by rw [← heq]; exact hv.2.2.1
  have ha : |critical g z| < D.R := by
    rw [← heq]
    exact (h.path _ ht).2.trans (half_lt_self D.hR)
  have hav : |critical g z| < fc.fb.A₀ := by
    rw [← heq]
    have ha' : |g.low z.v| < fc.A_c := hv.2.1
    linarith only [ha',fc.hA_eq,fc.fb.hA₀_pos]
  have hvv : ‖z.v‖ < fc.fb.V₀ := by
    have hv' : ‖z.v‖ < fc.V_c := hv.1.2.1
    linarith only [hv',fc.hV_eq,fc.fb.hV₀_pos]
  have hφ := (eigen_zero_phi fc n z (B := B) hc.1 hc.2.1 hv.1 hh).2
  rw [zero_smul,zero_sub] at hφ
  have hR : ∀ y : X, ‖y‖ < ip.R_inc →
      Real.sqrt 2 * (1 + (μ p 1)⁻¹) * Real.sqrt (∑' j : ℕ, (q p j)⁻¹) * ‖y‖ < ip.R_val := by
    intro y hy
    have := mu_pos fc.fb.hL one_pos
    exact (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_lt ip.hR_val_cover
  have hvb : ‖z.v‖ < D.R := (h.path _ ht).1
  exact (psi_mem_X2 fc n ip.hM_d1g_nn ip.hM_d1g_1_nn ip.hM_d1g_2_nn hvv hav hsp
    h.red.2.2.2.2.2.2.1 hφ (hR _ (D.graph n ha hvb)) (hR _ (hvb.trans_le D.hinc))
    ip.hd1g_cd ip.hd1g_0 ip.hd1g_1 ip.hd1g_2).1

def contactResidue (p : Model) (n : ℕ) (g : Chart) (z : Contact) :=
  (4*κ p n g z)⁻¹ • psi p n g z

lemma ReducedWindow.residue_summable (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    Summable fun j : ℕ => q p j * (contactResidue p n (buildChart ip.rp.fc n) z j)^2 := by
  let a := (4*κ p n (buildChart ip.rp.fc n) z)⁻¹
  refine ((h.psi_summable hc).mul_left (a^2)).congr ?_
  intro j
  simp only [contactResidue,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,a]
  ring

lemma ReducedWindow.finite_limit (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) {I : X} {P f : ℝ → X}
    (hm : mild p n 1 0 (Ico 0 z.T) I f P)
    (hi : IntegrableOn (fun s => f s + (z.T-s)⁻¹ •
        contactResidue p n (buildChart ip.rp.fc n) z) (Ioc 0 z.T)) :
    let g := buildChart ip.rp.fc n
    ∃ pStar : X, Tendsto (fun d => P (z.T-d) - (Real.log d / (4*κ p n g z)) • psi p n g z)
      (𝓝[>] 0) (𝓝 pStar) := by
  simpa only [contactResidue,smul_smul,div_eq_mul_inv] using
    logarithmic_limit h.red.1 (h.residue_summable hc) hm hi

end FoldExit.Incoming
