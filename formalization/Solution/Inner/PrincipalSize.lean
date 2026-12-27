module

public import Solution.Inner.ExitResidual

@[expose] public section

/-! # Uniform bounds for the three coefficients independent of fast input -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

lemma scaled_size (ht : |t| ≤ K) (hv : ‖v‖ ≤ M) : ‖t • v‖ ≤ K*M := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ht hv (norm_nonneg _) ((abs_nonneg _).trans ht)

lemma Flight.base_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    let g := buildChart ip.rp.fc n
    size (z.T,z.v,g.U B.ρ z.v) ≤ 9*B.b/8+ip.R_inc+ip.R_inc :=
  add_le_add (add_le_add ((abs_of_pos h.red.red.1).trans_le h.cap)
    h.end_frame.slow.le) h.end_frame.fast.le

lemma Flight.second_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    let g := buildChart ip.rp.fc n
    size (second p n g z B standardAiry) ≤ radius+radius*M+radius*(U*M) := by
  intro g
  have hb := h.estimates.coeff
  have hd : |delay p n g z standardAiry| ≤ radius := by
    change |(ScalarData.ofContact ip.rp.fc n z w).pole| ≤ radius
    have hp : 0 < (ScalarData.ofContact ip.rp.fc n z w).pole :=
      div_pos standardAiry_ζ_pos (betaOf_pos hb.kpos hb.npos)
    rw [abs_of_pos hp]
    linarith only [pole_radius hb]
  have hv := h.uniform.terminal h.red h.hb.1
  simp only [size,second,Prod.smul_mk,smul_eq_mul,mul_one]
  exact add_le_add (add_le_add hd (scaled_size hd hv))
    (scaled_size hd ((h.section_rate _).trans
      (mul_le_mul_of_nonneg_left hv (zero_le_one.trans h.surface.one))))

lemma Flight.log_rates (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    let g := buildChart ip.rp.fc n
    |FoldExit.J p n g z| ≤ 22*K ∧ ‖FoldExit.Y p n g z‖ ≤ 22*K*M+2*(A.Gbound*(5/4)) := by
  intro g
  have hb := h.estimates.coeff
  have hj : |FoldExit.J p n g z| ≤ 22*K :=
    (abs_sub _ _).trans ((add_le_add (shift_bound hb) (cubic_ratio hb)).trans_eq (by ring))
  have hk : 1/4 ≤ κ p n g z := hb.fold.1
  have hs : |(2*κ p n g z)⁻¹| ≤ 2 := by
    have hp : 0 < 2*κ p n g z := by linarith only [hk]
    rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith only [hk]
  exact ⟨hj,(norm_add_le _ _).trans (add_le_add
    (scaled_size hj (h.uniform.terminal h.red h.hb.1)) (scaled_size hs h.psi_bound))⟩

def principalSize (A : OperatorWindow ip) (b M U K : ℝ) :=
  let Y := 22*K*M+2*(A.Gbound*(5/4))
  9*b/8+ip.R_inc+ip.R_inc+(radius+radius*M+radius*(U*M))+(22*K+Y+U*Y)

lemma Flight.principal_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N) (y : Exit) :
    let t := exitTerms p n (buildChart ip.rp.fc n) z B y
    size t.E0+size t.E2+size t.Elog ≤ principalSize A B.b M U K := by
  intro t
  exact add_le_add (add_le_add h.base_size h.second_size)
    (add_le_add (add_le_add h.log_rates.1 h.log_rates.2)
      ((h.section_rate _).trans (mul_le_mul_of_nonneg_left h.log_rates.2
        (zero_le_one.trans h.surface.one))))

end FoldExit.Inner
