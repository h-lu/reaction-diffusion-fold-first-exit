module

public import Solution.Incoming.OuterWindow

@[expose] public section

/-! # Exponential decay of the fast discrepancy in the zero-order norm -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}

def fastDifference (ip : IncomingParams p) (n : ℕ) (r : Run) (a : ℝ) :=
  coefficients p (r.u a - (buildChart ip.rp.fc n).lower (r.v a))

lemma OuterWindow.continuous_fast (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    ContinuousOn (fastDifference ip n r) (Icc s t) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  have hs : Icc s t ⊆ Icc 0 r.t := fun _ hy => Ioc_subset_Icc_self (w.inRun hy)
  have hl : ContinuousOn (fun a => (buildChart ip.rp.fc n).lower (r.v a)) (Icc s t) :=
    fun a ha => (lower_continuous hc (w.domain a ha).lower (w.domain a ha).positive
      ).comp_continuousWithinAt (f := r.v) (hv.2.1.mono hs a ha)
  exact (coefficients p).continuous.comp_continuousOn ((hu.2.1.mono hs).sub hl)

lemma OuterWindow.differential (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (a : ℝ) (ha : a ∈ Icc s t) :
    let W := fastDifference ip n r a - movingReference ip n r e a
    ∃ d, HasDerivWithinAt (fastDifference ip n r) d (Iic a) a ∧
      inner ℝ d W ≤ -(energyRate p * k⁻¹) * ‖W‖^2 + forcingCost A ((k⁻¹)^2) e N * ‖W‖ := by
  intro W
  have hr := w.domain a ha
  have ht := w.inRun ha
  obtain ⟨Y,hy,hu⟩ := h.fast_velocity ht
  obtain ⟨V,hd,_,hv,_⟩ := h.slow_velocity A w.eps ht (w.start.trans ha.1)
  have hU := (hr.lower_diff hc hr.positive).hasFDerivAt.comp_hasDerivWithinAt a hd
  rw [map_smul] at hU
  have hder := (coefficients p).hasFDerivAt.comp_hasDerivWithinAt a (hy.sub hU)
  refine ⟨_,hder,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr.scale
  have hs := Ioc_subset_Icc_self ht
  have hp := ((h.stopped.mild le_rfl).1.2.2 a hs).1
  have hb := hr.outer_energy A hc h₁ h₂ h₃ ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
    w.radius (h.small_fields a hs).1 (w.size a ha) hp hu hv
  dsimp only at hb
  rw [Real.sqrt_sq (inv_nonneg.mpr hr.pos.le)] at hb
  rw [show W = coefficients p (outerError ip n e (r.u a) (r.v a)) by
    unfold W fastDifference movingReference outerError
    rw [map_sub (coefficients p) (_-_) _]]
  exact hb

def outerCost (A : OperatorWindow ip) (e s t k N : ℝ) :=
  Real.exp (-(energyRate p*k⁻¹)*(t-s))*(N + e*(A.Rbound*k^2)) +
    (forcingCost A ((k⁻¹)^2) e N + motionCost A k e s)/(energyRate p*k⁻¹)

lemma OuterWindow.decay (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    spatial p 0 (outerError ip n e (r.u t) (r.v t)) ≤ outerCost A e s t k N := by
  have hs := left_mem_Icc.mpr w.order
  have hr := w.domain s hs
  have hN := max_le_iff.mp (w.size s hs)
  have hγ := mul_pos (energyRate_pos ip.rp.fc.fb.hL) (inv_pos.mpr hr.pos)
  have hm := moving_barrier w.order hγ
    (forcingCost_nonneg A ((k⁻¹)^2) h.he.1.le (h.he.1.le.trans hN.1))
    (motionCost_nonneg A k h.he.1 w.start) (w.continuous_fast h hc) (w.continuous_ref h)
  have hdec := hm (fun a ha => by
    filter_upwards [Ioo_mem_nhdsLT ha.1] with b hb
    exact w.reference h ⟨hb.1.le,hb.2.le.trans ha.2⟩ (Ioc_subset_Icc_self ha) hb.2.le)
    (fun a ha => w.differential h hc a (Ioc_subset_Icc_self ha))
  rw [← coefficients_norm,outerError,map_sub]
  refine hdec.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) le_rfl)
  rw [fastDifference,movingReference,← map_sub,coefficients_norm]
  refine (energy_le _ _).trans ((norm_sub_le _ _).trans (add_le_add hN.2 ?_))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.he.1]
  exact mul_le_mul_of_nonneg_left (hr.R A) h.he.1.le

end FoldExit.Incoming
