module

public import Solution.Wave.MeanClock

@[expose] public section

/-! # Lower bound at the earlier physical section -/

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

def meanGap (r r' : Run) (t : ℝ) := mean r t - mean r' t

lemma pulse_forcing (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (h' : Entry S J q₀ n e y z' r') (he : e < R) (he' : e ≤ 1)
    (hw : Pulse p r A L) (hw' : Pulse p r' 0 L) (hs : x.2 = y.2) (hT : r.t ≤ T)
    (ht : t ∈ Icc 0 r.t) (ht' : t ∈ Icc 0 r'.t) :
    A^2/8 * Real.exp (-(2*L)*t) - speedCost M T * (A/L)^2 - M * |meanGap r r' t| ≤
      velocity p n r e t - velocity p n r' e t := by
  have ha := W.range h he ht
  have hb := W.range h' he ht'
  have hsp := hw.speed W h he he' hT ht
  have hsv : avg (r'.v t) = avg (r.v t) := by
    rw [avg_v_eq h.he.1.le (h'.stopped.mild le_rfl).2 ht',
      avg_v_eq h.he.1.le (h.stopped.mild le_rfl).2 ht,hs]
  obtain ⟨hu,hv⟩ := hw'.flat W h' he he' ht'
  have hv' : velocity p n r' e t = p.f (avg (r'.u t),avg (r.v t),e) := by
    rw [← hsv]
    exact flat_reaction ip.rp.fc.fb.hL (hb.safe ip.rp.fc.fb.hL W.scalar) hu hv
  have hh := hb.mean
  unfold meanState at hh hsp
  rw [hsv] at hh
  have hl := (abs_le.mp (mean_lip W.scalar hh ha.mean)).1
  rw [hv']
  unfold meanGap mean velocity
  linarith only [hl,hsp]

def rankFloor (ip : IncomingParams p) (B : Box) (M T : ℝ) :=
  max (fastMax ip / B.ρ) (threshold M T (speedCost M T))

theorem pulse_clock (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (h' : Entry S J q₀ n e y z' r') (he : e < R) (he' : e ≤ 1)
    (hw : Pulse p r A L) (hw' : Pulse p r' 0 L) (hs : x.2 = y.2) (hT : r.t ≤ T)
    (hA : 0 < A) (hi : mean r 0 = mean r' 0) (hi' : mean r 0 ≤ 0)
    (hh : mean r r.t = B.ρ) (hh' : mean r' r'.t = B.ρ)
    (hl : rankFloor ip B M T ≤ L) :
    scaleFactor M T*(A^2/L) ≤ fastMax ip * |r.t - r'.t| := by
  let t := min r.t r'.t
  have ht : 0 ≤ t := le_min h.stopped.pos.le h'.stopped.pos.le
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  have hf := mean_delay h hi' hh h₁
  have hf' := mean_delay h' (hi ▸ hi' : mean r' 0 ≤ 0) hh' h₁
  have hp : 1 ≤ L*t := by
    unfold t
    rw [mul_min_of_nonneg _ _ hw.pos.le]
    exact le_min hf hf'
  have hc : ContinuousOn (meanGap r r') (Icc 0 t) :=
    (mean_cont h (min_le_left _ _)).sub (mean_cont h' (min_le_right _ _))
  refine le_trans ?_ (mean_at_earlier h h' hh hh')
  refine signed_gain (F := meanGap r r') (t := t) W.scalar.one (speedCost_nn W.scalar.one T) hA hw.pos
    ⟨ht,(min_le_left _ _).trans hT⟩ hp h₂ hc (sub_eq_zero.mpr hi) ?_
  intro s hst
  have ha : s ∈ Ioc 0 r.t := ⟨hst.1,hst.2.trans (min_le_left _ _)⟩
  have hb : s ∈ Ioc 0 r'.t := ⟨hst.1,hst.2.trans (min_le_right _ _)⟩
  exact ⟨_,(mean_deriv h ha).sub (mean_deriv h' hb),
    pulse_forcing W h h' he he' hw hw' hs hT (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb)⟩

end FoldExit.Wave
