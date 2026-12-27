module

public import Solution.Correction.PatchLimits

public section

/-! # Multiplication bounds in the strong and negative norms -/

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

lemma strong_product {u : X} (hc : Convolution.controls p k u L) (hL : 0 < p.L)
    (hv : Sob p k v A) : Sob p k (specMul p u v) (L*A) := by
  obtain ⟨C,hu,hb⟩ := hc
  exact (sob_product hL hu hv).mono (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (cost_le p (le_refl k)) hu.nn).trans hb) hv.nn)

lemma Patch.bound_pos (H : Patch h) : 0 < fieldBound p B H.δ :=
  add_pos_of_pos_of_nonneg H.radius ((abs_nonneg _).trans (le_max_right _ _))

lemma Patch.multiplier (H : Patch h) (hf : regularOn φ h.R) :
    ∃ L > (0:ℝ), ∀ {u v u' v' : X}, Zone h H.δ u v → Zone h H.δ u' v' →
      Convolution.controls p (order p) (along p φ u v u' v') L := by
  obtain ⟨M,hM,hb⟩ := chord_bound ip.rp.fc.fb.hL hf ip.hR_inc_pos.le
    h.W.region.cover (order p)
  have hp := one_pos.trans_le hM
  have hc := cost_pos p (order p)
  have ha := H.bound_pos
  refine ⟨cost p (order p)*(M*(1+fieldBound p B H.δ)),by positivity,?_⟩
  intro u v u' v' hu hu'
  exact Convolution.controls.of_sob (hb hu.range hu'.range hu.fields.fast hu.fields.slow
    hu'.fields.fast hu'.fields.slow)

lemma Zone.shift_formula (hz : Zone h δ u v) (hz' : Zone h δ u' v') (hf : regularOn φ h.R)
    (γ : ℝ) :
    react p φ 0 u' v'-react p φ 0 u v-γ • (u'-u) =
      row p (along p (dx φ) u v u' v'-flat γ) (along p (dy φ) u v u' v') (u'-u) (v'-v) := by
  have hL := ip.rp.fc.fb.hL
  rw [react_chord hL hf hz.range hz'.range,sub_self,zero_smul,add_zero]
  apply values_ext hL
  intro x _
  simp only [row,along,value_subtract hL,value_add hL,value_smul,value_specMul hL,Spectral.value_flat]
  ring

lemma Zone.pure_formula (hz : Zone h δ u v) (hz' : Zone h δ u' v) (hf : regularOn φ h.R)
    (γ : ℝ) :
    react p φ 0 u' v-react p φ 0 u v-γ • (u'-u) =
      specMul p (along p (dx φ) u v u' v-flat γ) (u'-u) := by
  rw [hz.shift_formula hz' hf,row,sub_self]
  have hL := ip.rp.fc.fb.hL
  apply values_ext hL
  intro x _
  simp only [value_add hL,value_specMul hL,value_zero,mul_zero,add_zero]

end FoldExit.Correction
