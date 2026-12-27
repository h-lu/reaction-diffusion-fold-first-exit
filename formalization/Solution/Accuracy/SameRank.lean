module

public import Solution.Accuracy.FlowGap

@[expose] public section

/-! # Control up to the earlier hitting time at fixed rank and parameter -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}

def amplification (ip : IncomingParams p) (b e : ℝ) :=
  Real.exp (lipschitz ip e * (2*b/e))

lemma common_gap (hh : 1 ≤ p.h) (h : Entry S J q₀ n e x z r)
    (h' : Entry S J q₀ n e y z' r') (ht : t ∈ Icc 0 (min r.t r'.t)) :
    distance r r' t ≤ amplification ip B.b e * ‖x-y‖ := by
  let T := min r.t r'.t
  have hT : 0 ≤ T := le_min h.stopped.pos.le h'.stopped.pos.le
  obtain ⟨hu,hv⟩ := h.stopped.mild (min_le_left r.t r'.t)
  obtain ⟨hu',hv'⟩ := h'.stopped.mild (min_le_right r.t r'.t)
  have hd : ContinuousOn (distance r r') (Icc 0 T) :=
    ((hu.2.1.sub hu'.2.1).prodMk (hv.2.1.sub hv'.2.1)).norm
  have hb := fun s (hs : s ∈ Icc 0 T) => source_gap h h'
    ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have ha : ∀ s ∈ Icc 0 T, distance r r' s ≤ ‖x-y‖+(∫ _ in (0:ℝ)..s, (0:ℝ))+
      lipschitz ip e * ∫ t in (0:ℝ)..s, distance r r' t := by
    intro s hs
    rw [intervalIntegral.integral_zero,add_zero]
    exact max_le
      (mild_gap hs zero_le_one hd hu hu' ((projection_gap hh _ _ _).trans (le_max_left _ _))
        (fun i hi => (hb i hi).1))
      (mild_gap hs h.he.1.le hd hv hv' ((projection_gap hh _ _ _).trans (le_max_right _ _))
        (fun i hi => (hb i hi).2))
  have hg := gronwall_forcing_exp hT (lip_pos ip e) hd continuousOn_const ha t ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero,sub_zero] at hg
  have hu : t ≤ 2*B.b/e := (le_div_iff₀' h.he.1).mpr
    ((mul_le_mul_of_nonneg_left (ht.2.trans (min_le_left _ _)) h.he.1.le).trans h.stopped.time)
  exact hg.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hu (lip_pos _ _).le)) (norm_nonneg _))

lemma common_time (hh : 1 ≤ p.h) (h : Entry S J q₀ n e x z r)
    (h' : Entry S J q₀ n e y z' r') (hs : separates B.ρ r) (hs' : separates B.ρ r')
    (hr : avg (r.u r.t) = B.ρ) (hr' : avg (r'.u r'.t) = B.ρ) :
    rise B.ρ * min 1 |r.t-r'.t| ≤ amplification ip B.b e * ‖x-y‖ := by
  let t := min r.t r'.t
  have hb := earlier_mean (B:=B) hs hs' h.stopped.pos h'.stopped.pos hr hr'
  have hm : avg (r.u t-r'.u t) = avg (r.u t)-avg (r'.u t) := map_sub avgCLM _ _
  dsimp only at hb
  rw [← hm] at hb
  exact hb.trans ((mean_le _).trans ((le_max_left _ _).trans
    (common_gap hh h h' (right_mem_Icc.mpr (le_min h.stopped.pos.le h'.stopped.pos.le)))))

end FoldExit.Accuracy
