module

public import Solution.Correction.LinearGain

public section

/-! # Elliptic regularity near the incoming equilibrium -/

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

lemma self_along (p : Model) (φ : Reaction) (u v : X) : along p φ u v u v = react p φ 0 u v := by
  have hm (y : X) (s : ℝ) : Tails.mix y y s = y := by rw [Tails.mix,← add_smul,sub_add_cancel,one_smul]
  simp [along,chord,between,mix_self,hm]

lemma Patch.damped (H : Patch h) (hz : Zone h H.δ u v) :
    Convolution.controls p (order p) (rx p p.f u v-flat (-damping p B)) (damping p B/4) := by
  simpa only [self_along] using H.shift hz hz

lemma Patch.smooth_field (H : Patch h) (hf : regularOn φ h.R) :
    ∃ L > (0:ℝ), ∀ {u v : X}, Zone h H.δ u v → Sob p (order p) (react p φ 0 u v) L := by
  obtain ⟨M,hm,hb⟩ := tame_reaction ip.rp.fc.fb.hL hf (order p) ip.hR_inc_pos.le h.W.region.cover
  have hM := one_pos.trans_le hm
  have ha := H.bound_pos
  refine ⟨M*(1+fieldBound p B H.δ),by positivity,?_⟩
  intro u v hz
  exact hb hz.range.small hz.range.fast hz.range.slow hz.fields.fast hz.fields.slow

lemma Patch.gain (H : Patch h) (hj : j ≤ order p) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {u v w y : X} {C : ℝ}, Zone h H.δ u v →
      Linear p n (rx p p.f u v) w y → shifted p j y C → Sob p j w (K*C) := by
  obtain ⟨L,hl,he⟩ := H.multiplier (h.W.region.fast.partial (1,0,0))
  obtain ⟨K,hK,hb⟩ := linear_gain p j ip.rp.fc.fb.hL h.W.slope hl
  refine ⟨K,hK,?_⟩
  intro n u v w y C hz hlin hy
  have ha := he hz hz
  rw [self_along] at ha
  exact hb hlin (control_drop (H.damped hz) hj) (control_drop ha hj) hy

lemma Patch.lower_gain (H : Patch h) (hj : j ≤ order p) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {v w : X} {C : ℝ}, AtRoot ip n v →
      Zone h H.δ (lowerU ip.rp.fc n v) v → proj n w = w → shifted p j w C →
      Sob p j (lowerD ip.rp.fc n v w) (K*C) := by
  obtain ⟨L,hl,he⟩ := H.smooth_field (h.W.region.fast.partial (0,1,0))
  obtain ⟨K,hK,hb⟩ := H.gain hj
  have hp := cost_pos p j
  refine ⟨K*(cost p j*L),by positivity,?_⟩
  intro n v w C hr hz hw hy
  rw [mul_assoc]
  exact hb hz (hr.linear hw) (shifted_product ip.rp.fc.fb.hL ((he hz).drop hj) hy)

end FoldExit.Correction
