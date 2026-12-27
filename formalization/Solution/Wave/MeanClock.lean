module

public import Solution.Wave.PulseGain

@[expose] public section

/-! # Speed and time control from the mild equation for the mean -/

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
variable {A : ℝ}
open FoldExit.Inner

def mean (r : Run) (t : ℝ) := avg (r.u t)
def velocity (p : Model) (n : ℕ) (r : Run) (e t : ℝ) := avg (F p n e (r.u t) (r.v t))

lemma mean_deriv (h : Entry S J q₀ n e x z r) (ht : t ∈ Ioc 0 r.t) :
    HasDerivWithinAt (mean r) (velocity p n r e t) (Iic t) t := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  obtain ⟨_,hT,hs,_⟩ := h.stopped.extend
  exact avg_left_deriv hu (fast_continuous ip.rp.fc.fb.hL n hu.2.1 hv.2.1
    (fun s hx => hs s ⟨hx.1,hx.2.trans hT.le⟩)) ht

lemma mean_cont (h : Entry S J q₀ n e x z r) (ht : t ≤ r.t) :
    ContinuousOn (mean r) (Icc 0 t) :=
  avgCLM.continuous.comp_continuousOn (h.stopped.mild ht).1.2.1

lemma mean_move (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t) :
    mean r r.t - mean r t ≤ fastMax ip * (r.t-t) := by
  have he : e ∈ Icc 0 ip.e_safe := ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
  have hu := mild_restrict_right zero_le_one ht.1 ht.2 (h.stopped.mild le_rfl).1
  have hh := avg_mild zero_le_one ht.2 (right_mem_Icc.mpr ht.2) hu
  unfold mean
  rw [hh,add_sub_cancel_left]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ in t..r.t, fastMax ip := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.2 (ae_of_all _ ?_) intervalIntegrable_const
      intro s hs
      rw [Real.norm_eq_abs]
      obtain ⟨ha,hb⟩ := Accuracy.inside h ⟨ht.1.trans hs.1.le,hs.2⟩
      exact (mean_le _).trans (fastMax_bound ip _ he ha hb)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

lemma mean_delay (h : Entry S J q₀ n e x z r) (hi : mean r 0 ≤ 0)
    (hh : mean r r.t = B.ρ) (hl : fastMax ip / B.ρ ≤ L) : 1 ≤ L*r.t := by
  have hb := mean_move h (left_mem_Icc.mpr h.stopped.pos.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl h.stopped.pos.le)
  rw [div_mul_eq_mul_div,one_le_div h.hρ]
  linarith only [hi,hh,hb]

lemma mean_at_earlier (h : Entry S J q₀ n e x z r) (h' : Entry S J q₀ n e y z' r')
    (hh : mean r r.t = B.ρ) (hh' : mean r' r'.t = B.ρ) :
    mean r (min r.t r'.t) - mean r' (min r.t r'.t) ≤ fastMax ip * |r.t - r'.t| := by
  rcases le_or_gt r.t r'.t with ht|ht
  · rw [min_eq_left ht,hh,← hh',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact mean_move h' ⟨h.stopped.pos.le,ht⟩
  rw [min_eq_right ht.le,hh']
  exact (sub_nonpos.mpr (h.stopped.prior _ ⟨h'.stopped.pos.le,ht⟩).le).trans
    (mul_nonneg (fastMax_pos _).le (abs_nonneg _))

lemma flat_reaction (hL : 0 < p.L) (hs : safe p e v w)
    (hv : v = flat (avg v)) (hw : w = flat (avg w)) :
    avg (F p n e v w) = p.f (avg v,avg w,e) := by
  rw [F,avg_project,← average_eq hL]
  have he : (∫ x in -(p.L/2)..p.L/2, value p (bundle (pointwise p p.f e v w)) x) =
      ∫ _ in -(p.L/2)..p.L/2, p.f (avg v,avg w,e) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith only [hL] : -(p.L/2) ≤ p.L/2)]
    intro x hx
    rw [reaction_value (f := p.f) hL (fun x hx => (contDiffAt_f_reaction
      (hs.1 x hx).1).continuousAt) hs.2.1 hx]
    have hu : value p v x = avg v := (congrArg (fun u => value p u x) hv).trans (Spectral.value_flat _ _ _)
    have hu' : value p w x = avg w := (congrArg (fun u => value p u x) hw).trans (Spectral.value_flat _ _ _)
    rw [hu,hu']
  rw [he,intervalIntegral.integral_const,smul_eq_mul,show p.L/2 - -(p.L/2) = p.L by ring,
    mul_div_cancel_left₀ _ hL.ne']

end FoldExit.Wave
