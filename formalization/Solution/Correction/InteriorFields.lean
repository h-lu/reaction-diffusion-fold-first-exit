module

public import Solution.Correction.InteriorSlice

@[expose] public section

/-! # Strong comparison of the two reduced fields after any positive time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}
variable {P' : ℝ → X}

abbrev tailOrder (p : Model) := 2*p.h

lemma scaled_tail (hu : Sob p (tailOrder p) u A) (n : ℕ) :
    ‖high n u‖ ≤ A*scale p n := by
  have hb : Sob p (0+2*p.h) u A := by rwa [zero_add]
  rw [scale,← div_eq_mul_one_div]
  exact (gain_tail hb n).norm

lemma Slice.fast_gap (ha : Slice H a) :
    ∃ M > (0:ℝ), ∀ {n x t}, Interior H a n x t → ‖diffFast ip m n x t‖ ≤ M*scale p n := by
  obtain ⟨L,hL,hm⟩ := H.multiplier (h.W.region.fast.partial (0,1,0))
  obtain ⟨A,hA,hr⟩ := ha.regular (tailOrder p)
  obtain ⟨C,hC,hv⟩ := ha.slow_gap 0
  have hg : 0 < damping p B := h.W.slope
  refine ⟨(2*L/damping p B+2*A)*(C+1),by positivity,?_⟩
  intro n x t r
  have hz := r.zone n
  have hz' := r.zone 0
  obtain ⟨hp,hl⟩ := H.stationary_data n r.member r.time
  have hl' := (H.stationary_data 0 r.member r.time).2
  rw [F,proj_zero] at hl'
  have hi := projected_inverse hg (v := field ip p.f m n x t) (v' := field ip p.f m 0 x t) hl hl' hp 0
  unfold field at hi
  rw [hz.shift_formula hz' h.W.region.fast] at hi
  have hs := row_bound ip.rp.fc.fb.hL (Nat.zero_le _) (H.shift hz hz') (hm hz hz') (diffFast ip m n x t) (diffSlow p m n x t)
  have ht := hi.trans (add_le_add hs le_rfl)
  simp only [lower_zero] at ht
  have hu := scaled_tail (hr r.toOnPatch r.start 0).fast n
  rw [mul_comm A] at hu
  rw [mul_assoc,add_mul C,one_mul]
  exact (absorb_static hg (norm_nonneg _) (norm_nonneg _) hA.le hL.le (scale_pos p n).le
    (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hg.le)))).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hv r).norm le_rfl) (by positivity))

lemma Slice.field_regular (ha : Slice H a) (hf : regularOn φ h.R) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ {n x t}, OnPatch H n x t → a ≤ t → ∀ i,
      Sob p j (field ip φ m i x t) A := by
  obtain ⟨A,hA,hr⟩ := ha.regular j
  obtain ⟨M,hm,hb⟩ := tame_reaction ip.rp.fc.fb.hL hf j ip.hR_inc_pos.le h.W.region.cover
  have hM := one_pos.trans_le hm
  refine ⟨M*(1+A),by positivity,?_⟩
  intro n x t r ht i
  have hz := (r.zone i).range
  exact hb hz.small hz.fast hz.slow (hr r ht i).fast (hr r ht i).slow

lemma Slice.field_gap (ha : Slice H a) (hf : regularOn φ h.R) :
    ∃ M > (0:ℝ), ∀ {n x t}, Interior H a n x t →
      ‖field ip φ m 0 x t-field ip φ m n x t‖ ≤ M*scale p n := by
  obtain ⟨A,hA,hf'⟩ := ha.fast_gap
  obtain ⟨C,hC,hv⟩ := ha.slow_gap 0
  obtain ⟨L,hL,he⟩ := H.reaction_gap hf
  refine ⟨L*(A+C),by positivity,?_⟩
  intro n x t r
  have hb := he (r.zone n) (r.zone 0) (Nat.zero_le _)
  simp only [lower_zero] at hb
  rw [mul_assoc,add_mul]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add (hf' r) (hv r).norm) hL.le)

end FoldExit.Correction
