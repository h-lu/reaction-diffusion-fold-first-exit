module

public import Solution.Wave.FreeHeat

@[expose] public section

/-! # A single fast input produces only a small slow energy -/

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

def pulseCost (M T : ℝ) := Real.exp (2*M*T)*(2*M)

lemma pulseCost_pos (hM : 1 ≤ M) (T : ℝ) : 0 < pulseCost M T :=
  mul_pos (Real.exp_pos _) (mul_pos two_pos (one_pos.trans_le hM))

structure Pulse (p : Model) (r : Run) (A L : ℝ) : Prop where
  pos : 0 < L
  nn : 0 ≤ A
  slow : Q (r.v 0) = 0
  fast : ∀ t, 0 ≤ t → spatial p 0 (free p r t) = A * Real.exp (-L*t)

variable {A : ℝ}

lemma Pulse.integral (h : Pulse p r A L) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, spatial p 0 (free p r s)) ≤ A/L := by
  have he : (∫ s in (0:ℝ)..t, spatial p 0 (free p r s)) =
      ∫ s in (0:ℝ)..t, A * Real.exp (-L*s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => h.fast s hs.1
  rw [he,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (int_exp_neg_le h.pos) h.nn).trans_eq
    (by rw [← mul_div_assoc,mul_one])

lemma Pulse.bound (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (he : e < R) (he' : e ≤ 1) (hw : Pulse p r A L) (hT : r.t ≤ T) (ht : t ∈ Icc 0 r.t) :
    remainder p r t ≤ pulseCost M T * (A/L) := by
  have hM : 0 < 2*M := mul_pos two_pos (one_pos.trans_le W.scalar.one)
  have hc := remainder_cont h
  have hf : ContinuousOn (fun s => spatial p 0 (free p r s)) (Icc 0 r.t) :=
    (spatial_continuous p 0).comp_continuousOn ((continuousOn_heat p _).mono Icc_subset_Ici_self)
  have hb : ∀ s ∈ Icc 0 r.t, remainder p r s ≤ 2*M*(A/L) + (∫ _ in (0:ℝ)..s, (0:ℝ))
      + 2*M*∫ y in (0:ℝ)..s, remainder p r y := by
    intro s hs
    refine (remainder_energy W h he he' hw.slow hs).trans ?_
    have hsub : Icc 0 s ⊆ Icc 0 r.t := Icc_subset_Icc_right hs.2
    rw [intervalIntegral.integral_add ((hc.mono hsub).intervalIntegrable_of_Icc hs.1)
        ((hf.mono hsub).intervalIntegrable_of_Icc hs.1),mul_add,intervalIntegral.integral_zero,
      add_zero,add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hw.integral hs.1) hM.le) _
  have hg := gronwall_forcing_exp h.stopped.pos.le hM hc continuousOn_const hb _ ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero,sub_zero] at hg
  unfold pulseCost
  rw [mul_assoc (Real.exp _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.2.trans hT) hM.le))
      (mul_nonneg hM.le (div_nonneg hw.nn hw.pos.le)))

end FoldExit.Wave
