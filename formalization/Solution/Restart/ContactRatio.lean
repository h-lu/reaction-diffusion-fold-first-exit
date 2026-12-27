module

public import Solution.Restart.RestartJump

public section

/-! # Relative contact times on the inner scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift

lemma jumps (P : Seed h x ys τ e g v) :
    Tendsto (fun i => ‖difference p m x ys τ i‖/η (e i)^2) atTop (𝓝 0) ∧
    Tendsto (difference p m x ys τ) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := seed_jump P
  have h₁ := (P.fine.ratio.const_mul C).add ((eta_at_zero.comp P.fine.eps).const_mul (2*h.S.V))
  have h₂ := (P.fine.limit.const_mul C).add
    ((P.fine.eps.mono_right nhdsWithin_le_nhds).const_mul (2*h.S.V))
  simp only [Function.comp_def,mul_zero,add_zero] at h₁ h₂
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
      (norm_nonneg _) (sq_nonneg _)) ?_ h₁,tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb h₂)⟩
  filter_upwards [P.fine.positive,hb] with i he hi
  refine (div_le_div_of_nonneg_right hi (sq_nonneg _)).trans_eq ?_
  have hh : e i / η (e i)^2 = η (e i) := by
    rw [div_eq_iff (sq_pos_of_pos (eta_positive he)).ne',← pow_succ',eta_cube he]
  rw [add_div,mul_div_assoc,mul_div_assoc (2*h.S.V),hh]

lemma common_start (P : Seed h x ys τ e g v) (hy : y ∈ ball p B) :
    τ ∈ Ico 0 (common m (down p y.2) (down p x.2)) := by
  have ht : τ < θ := by linarith only [P.time,P.short]
  exact ⟨P.time.le,lt_min (ht.trans ((h.first hy 0).trans_le (min_le_left _ _))) P.before.2⟩

lemma contact_ratio (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => ((contact p 0 m (ys i)).T-(contact p 0 m x).T)/η (e i)^2)
      atTop (𝓝 0) := by
  have hh := (jumps P).1.const_mul (timeCost ip)
  rw [mul_zero] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh)
  filter_upwards [P.live] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (η (e i))),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (resume_time (ball_member h.hh hw hi.1)
    (ball_member h.hh hw P.base) (common_start P hi.1)) (sq_nonneg _)

lemma contact_field (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => (contact p 0 m (ys i)).v) atTop (𝓝 (contact p 0 m x).v) := by
  have hh := (jumps P).2.norm.const_mul (terminalCost ip W.M)
  rw [norm_zero,mul_zero] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh)
  exact P.live.mono fun i hi => resume_end (ball_member h.hh hw hi.1)
    (ball_member h.hh hw P.base) (common_start P hi.1)

end FoldExit.Restart
