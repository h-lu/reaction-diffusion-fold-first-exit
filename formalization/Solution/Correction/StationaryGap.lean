module

public import Solution.Correction.StationaryTail

public section

/-! # Stability of the lower stationary state at orders minus h and two minus h -/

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
variable {u₀ v₀ : ℝ}

lemma absorb_static (hg : 0 < γ) (hu : 0 ≤ u₀) (hv : 0 ≤ v₀) (ha : 0 ≤ A)
    (hl : 0 ≤ L) (he : 0 ≤ ε)
    (h : γ*u₀ ≤ γ/4*u₀+L*v₀+γ*(ε*A)) :
    u₀ ≤ (2*L/γ+2*A)*(v₀+ε) := by
  field_simp
  linarith only [h,mul_nonneg hg.le hu,mul_nonneg hl he,mul_nonneg (mul_nonneg hg.le ha) hv]

theorem Patch.static_gap (H : Patch h) :
    ∃ K > (0:ℝ), ∀ {u v u' v' : X} {n j : ℕ}, Zone h H.δ u v → Zone h H.δ u' v' →
      proj n u = u → lap p u (-F p n 0 u v) → lap p u' (-F p 0 0 u' v') →
      j ∈ Icc (order p) (order p+2) →
      ‖lower p j (u'-u)‖ ≤ K*(‖lower p j (v'-v)‖+scale p n) := by
  obtain ⟨L,hL,hm⟩ := H.multiplier (h.W.region.fast.partial (0,1,0))
  obtain ⟨M,hM,hb⟩ := h.W.region.source (order p)
  let A := fieldBound p B H.δ
  have ha : 0 < A := H.bound_pos
  let γ := damping p B
  have hg : 0 < γ := h.W.slope
  refine ⟨2*L/γ+2*(A+M*(1+A)),by positivity,?_⟩
  intro u v u' v' n j hz hz' hp hl hl' hj
  have hh := (hb 0 hz'.range.small hz'.range.fast hz'.range.slow hz'.fields).fast
  rw [F,proj_zero] at hl' hh
  have ht := stationary_tail h.hh hl' hz'.fields.fast hh hj.1 n
  have hi := projected_inverse hg (v := react p p.f 0 u v) (v' := react p p.f 0 u' v') hl hl' hp j
  rw [hz.shift_formula hz' h.W.region.fast] at hi
  have hs := row_bound ip.rp.fc.fb.hL hj.2 (H.shift hz hz') (hm hz hz') (u'-u) (v'-v)
  exact absorb_static hg (norm_nonneg _) (norm_nonneg _) (by positivity) hL.le
    (scale_pos _ _).le (hi.trans (add_le_add hs (mul_le_mul_of_nonneg_left ht hg.le)))

lemma Patch.initial_gap (H : Patch h) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b H.d x →
      weak p (order p) (equilibrium p m 0 x-equilibrium p m n x) ≤ scale p n*K ∧
      weak p (order p) (datum p 0 x-datum p n x) ≤ scale p n*K := by
  obtain ⟨L,hL,hu⟩ := H.static_gap
  let A := fieldBound p B H.δ
  have ha : 0 < A := H.bound_pos
  refine ⟨max (L*(A+1)) A,lt_of_lt_of_le ha (le_max_right _ _),?_⟩
  intro n x hx hy
  have hz := H.static_zone n hx hy
  have hz' := H.static_zone 0 hx hy
  have he : datum p 0 x-datum p n x = high n (datum p 0 x) := by simp [datum,high,proj_zero]
  have hw := tail_weak h.hh hz'.fields.slow n
  rw [← he] at hw
  have hs := scale_pos p n
  refine ⟨?_,hw.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le)⟩
  obtain ⟨hp,hl⟩ := static_data h n hx
  have hi := hu hz hz' hp hl (static_data h 0 hx).2
    (right_mem_Icc.mpr (Nat.le_add_right (order p) 2))
  refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) hL.le).trans ?_)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hs.le)
  unfold A
  ring

end FoldExit.Correction
