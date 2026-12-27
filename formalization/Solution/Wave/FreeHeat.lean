module

public import Solution.Wave.WorkingWindow

@[expose] public section

/-! # An energy estimate after subtraction of the free heat flow -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

def free (p : Model) (r : Run) (t : ℝ) := heat p t (Q (r.u 0))
def remainder (p : Model) (r : Run) (t : ℝ) :=
  spatial p 0 (Q (r.u t) - free p r t) + spatial p 0 (Q (r.v t))

lemma remainder_cont (h : Entry S J q₀ n e x z r) :
    ContinuousOn (remainder p r) (Icc 0 r.t) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  have hq : Continuous Q := by
    rw [show Q = ⇑QCLM from funext fun u => (QCLM_eq_Q u).symm]
    exact QCLM.continuous
  have hf : ContinuousOn (free p r) (Icc 0 r.t) :=
    (continuousOn_heat p _).mono Icc_subset_Ici_self
  exact ((spatial_continuous p 0).comp_continuousOn
    ((hq.comp_continuousOn hu.2.1).sub hf)).add
    ((spatial_continuous p 0).comp_continuousOn (hq.comp_continuousOn hv.2.1))

lemma forced_energy (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) (hd : ContinuousOn d (Icc 0 T))
    (h : mild p n s 0 (Icc 0 T) v f u) (hb : ∀ y ∈ Icc 0 T, spatial p 0 (Q (f y)) ≤ d y) :
    spatial p 0 (Q (u t) - heat p (s*t) (Q (u 0))) ≤ ∫ y in (0:ℝ)..t, d y := by
  obtain ⟨_,hi,he⟩ := h.2.2 t ht
  let A := (coefficients p).comp QCLM
  have ht' : 0 ≤ s*t := mul_nonneg hs ht.1
  rw [sub_zero] at he
  rw [h.1,he,heat_Q_comm _ ht',← QCLM_eq_Q,← QCLM_eq_Q,map_add,add_sub_cancel_left,
    ← coefficients_norm]
  change ‖A _‖ ≤ _
  rw [← A.intervalIntegral_comp_comm hi]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
    ((hd.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  filter_upwards with y hy
  have h' := mul_nonneg hs (sub_nonneg.mpr hy.2)
  rw [ContinuousLinearMap.comp_apply,QCLM_eq_Q,coefficients_norm,← heat_Q_comm p h']
  exact (energy_heat p h' _).trans (hb y ⟨hy.1.le,hy.2.trans ht.2⟩)

lemma remainder_energy (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (he : e < R) (he' : e ≤ 1) (hw : Q (r.v 0) = 0) (ht : t ∈ Icc 0 r.t) :
    remainder p r t ≤ 2*M * ∫ y in (0:ℝ)..t, remainder p r y + spatial p 0 (free p r y) := by
  let D := fun t => M * (remainder p r t + spatial p 0 (free p r t))
  have hf : ContinuousOn (free p r) (Icc 0 r.t) :=
    (continuousOn_heat p _).mono Icc_subset_Ici_self
  have hd : ContinuousOn D (Icc 0 r.t) :=
    continuousOn_const.mul ((remainder_cont h).add ((spatial_continuous p 0).comp_continuousOn hf))
  have hm (y : ℝ) : M * (spatial p 0 (Q (r.u y)) + spatial p 0 (Q (r.v y))) ≤ D y := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans W.scalar.one)
    unfold remainder
    have hh := energy_triangle p (Q (r.u y) - free p r y) (free p r y)
    rw [sub_add_cancel] at hh
    linarith only [hh]
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  have hL := ip.rp.fc.fb.hL
  have hu' := forced_energy zero_le_one ht hd hu (fun y hy =>
    (energy_fast hL W.scalar (W.range h he hy)).trans (hm y))
  have hv' := forced_energy h.he.1.le ht hd hv (fun y hy => by
    rw [← QCLM_eq_Q,map_smul,QCLM_eq_Q,energy_smul,abs_of_pos h.he.1]
    exact (mul_le_of_le_one_left (spatial_nonneg _ _ _) he').trans
      ((energy_slow hL W.scalar (W.range h he hy)).trans (hm y)))
  rw [one_mul] at hu'
  rw [hw,← heatCLM_eq_heat p _ (mul_nonneg h.he.1.le ht.1),map_zero,sub_zero] at hv'
  refine (add_le_add hu' hv').trans_eq ?_
  dsimp only [D]
  rw [intervalIntegral.integral_const_mul,← two_mul,mul_assoc]

end FoldExit.Wave
