module

public import Solution.Resolvent.VariationField

@[expose] public section

/-! # Separating propagated and forced errors in the first variation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}

abbrev normalized (H : Patch h) (q : Selection h f) (s : Moment h a) (k : ℕ) :=
  s.radius • slowD ip k (s.slow k) (weighted H q s k) +
    s.margin • incomingK ip.rp.fc k (s.slow k)

lemma normalized_eq (q : Selection h f) (s : Moment h a) (r : Ready H a s.trial) (k : ℕ) :
    normalized H q s k = s.margin • q.forcing s.trial k s.time := by
  rw [normalized,weighted_eq q s r,map_smul,smul_smul,Moment.radius,
    Real.mul_self_sqrt s.interval.1.le,← smul_add]
  rfl

lemma separate_error (hr : 0 < r) (he : Real.sqrt r * Real.sqrt r = t)
    (hb : ‖t • u-t • v‖ ≤ L*(ε+‖Real.sqrt r • w-Real.sqrt r • y‖)) :
    ‖u-v‖ ≤ L*(Real.sqrt r)⁻¹*‖w-y‖ + L*ε*t⁻¹ := by
  have hs := Real.sqrt_pos.mpr hr
  have ht : 0 < t := he ▸ mul_pos hs hs
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hs] at hb
  rw [← mul_le_mul_iff_right₀ ht]
  refine hb.trans_eq ?_
  rw [← he]
  field_simp
  ring

theorem drive_comparison (ha : Slice H a) (q : Selection h f) :
    ∃ L > (0:ℝ), ∀ i : Trial h, Ready H a i → ∀ t ∈ Ico a i.finish,
      ‖q.forcing i i.n t-q.forcing i 0 t‖ ≤
        L*(Real.sqrt (i.finish-t))⁻¹*‖q.path i i.n t-q.path i 0 t‖ +
        L*i.precision*(i.finish-t)⁻¹ := by
  have hv : Close (a := a) (allowance H q) (normalized H q) :=
    (drift_close ha q).add (source_pair (allowance_alignment ha q))
  obtain ⟨L,hL,hb⟩ := hv.pair
  refine ⟨L,hL,?_⟩
  intro i r t ht
  let s : Moment h a := ⟨i,ha.pos,t,ht⟩
  have hh := (hb s).2.2
  dsimp only at hh
  rw [normalized_eq q s r,normalized_eq q s r,allowance,weighted_eq q s r,weighted_eq q s r] at hh
  exact separate_error s.interval.1 (Real.mul_self_sqrt s.interval.1.le) hh

theorem path_comparison (ha : Slice H a) (q : Selection h f) :
    ∃ L > (0:ℝ), ∀ i : Trial h, Ready H a i → ∀ t ∈ Ico a i.finish,
      ‖q.path i i.n t-q.path i 0 t‖ ≤
        Real.exp (2*L)*(‖q.path i i.n a-q.path i 0 a‖+L*i.precision*logWeight (i.finish-t)) := by
  obtain ⟨L,hL,hb⟩ := drive_comparison ha q
  refine ⟨L,hL,?_⟩
  intro i r t ht
  have hl := (r.segment q (Or.inl rfl)).solution ht
  have hr := (r.segment q (Or.inr rfl)).solution ht
  have hm := translated_sub hl hr
  have hh := pole_growth ht ((sub_le_self _ ha.pos.le).trans i.endpoints.2)
    (mul_pos hL (fine_pos p i.n)).le hL.le le_rfl hm
    (fun x hx => by rw [add_zero]; exact hb i r x ⟨hx.1,hx.2.trans_lt ht.2⟩)
  simpa only [add_zero] using hh

end FoldExit.Resolvent
