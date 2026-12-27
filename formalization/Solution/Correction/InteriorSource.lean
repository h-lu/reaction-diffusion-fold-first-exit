module

public import Solution.Correction.InteriorInverse

public section

/-! # Smooth velocities, lag and slow source on interior intervals -/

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

lemma Slice.velocity (ha : Slice H a) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ {n x t w}, OnPatch H n x t → a ≤ t →
      lap p (slowPath p m n x t) (w-redForce ip m n x t) → Sob p j w M := by
  obtain ⟨A,hA,hr⟩ := ha.regular (j+2)
  obtain ⟨C,hC,hb⟩ := h.W.region.source j
  refine ⟨A+C*(1+A),by positivity,?_⟩
  intro n x t w r ht hl
  have hz := (r.zone n).range
  have h₁ := hr r ht n
  have hs : Sob p j (redForce ip m n x t) (C*(1+A)) :=
    (hb n hz.small hz.fast hz.slow (h₁.drop (Nat.le_add_right _ _))).slow
  simpa only [sub_add_cancel] using sob_add (lap_estimate h₁.slow hl) hs

lemma Slice.lag (ha : Slice H a) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ {n x t}, OnPatch H n x t → a ≤ t → Sob p j (lagAt ip m n x t) M := by
  obtain ⟨A,hA,hu⟩ := ha.field_regular (h.W.region.fast.partial (0,0,1)) j
  obtain ⟨C,hC,hv⟩ := ha.velocity j
  obtain ⟨K,hK,hy⟩ := ha.tangent j
  obtain ⟨L,hL,hb⟩ := ha.inverse j
  refine ⟨L*(A+K*C),by positivity,?_⟩
  intro n x t r ht
  obtain ⟨w,hp,hl⟩ := r.velocity (ha.pos.trans_le ht) n
  exact hb r ht ((r.root n).lag hl) (sob_sub (hu r ht n) (hy r ht hp (hv r ht hl)))

lemma Slice.source (ha : Slice H a) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ {n x t}, OnPatch H n x t → a ≤ t → Sob p j (sourceAt ip m n x t) M := by
  obtain ⟨A,hA,hu⟩ := ha.field_regular (h.W.region.slow.partial (1,0,0)) j
  obtain ⟨L,hL,he⟩ := ha.field_regular (h.W.region.slow.partial (0,0,1)) j
  obtain ⟨C,hC,hv⟩ := ha.lag j
  have := cost_pos p j
  refine ⟨cost p j*A*C+L,by positivity,?_⟩
  intro n x t r ht
  rw [sourceAt,(r.root n).correction h.W.region (r.zone n).range]
  exact sob_proj (sob_Q (sob_add
    (strong_product (Convolution.controls.of_sob (hu r ht n)) ip.rp.fc.fb.hL (hv r ht))
    (he r ht n))) n

lemma Slice.velocity_gap (ha : Slice H a) :
    ∃ C > (0:ℝ), ∀ {n x t w w'}, Interior H a n x t →
      lap p (slowPath p m n x t) (w-redForce ip m n x t) →
      lap p (slowPath p m 0 x t) (w'-redForce ip m 0 x t) →
      ‖w'-w‖ ≤ C*scale p n := by
  obtain ⟨K,hK,hv⟩ := ha.slow_gap (0+2)
  obtain ⟨A,hA,hu⟩ := ha.field_regular h.W.region.slow (tailOrder p)
  obtain ⟨C,hC,hg⟩ := ha.field_gap h.W.region.slow
  refine ⟨K+(A+C),by positivity,?_⟩
  intro n x t w w' r hl hl'
  have hb := (lap_estimate (hv r) (lap_subtract hl' hl)).norm
  let y := redForce ip m 0 x t
  let v := redForce ip m n x t
  have ht : ‖y-v‖ ≤ (A+C)*scale p n := by
    rw [show y-v = high n y + (proj n y-v) by unfold high; abel,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have he : high n y = high n (Q (field ip p.g m 0 x t)) := by
        unfold y redForce slowAt slow G high
        rw [proj_zero,← projCLM_eq_proj n (_+_),map_add,projCLM_eq_proj,proj_flat,
          projCLM_eq_proj,add_sub_add_left_eq_sub]
        rfl
      rw [he]
      exact scaled_tail (sob_Q (hu r.toOnPatch r.start 0)) n
    unfold y v redForce slowAt slow
    rw [slow_projection]
    exact (norm_proj_le _ _).trans ((norm_Q_le _).trans (hg r))
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub w' (w+(y-v)) w).trans (by
    rw [add_sub_cancel_left,show w'-(w+(y-v)) = w'-y-(w-v) by abel]
    exact add_le_add hb ht)

end FoldExit.Correction
