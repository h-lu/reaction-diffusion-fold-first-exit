module

public import Solution.Transport.RootHeight
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # The negative scalar derivative along the actual full solution -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}

lemma outer_absorption {w D : ℝ} (he : 0 < e) (hM : 1 ≤ M) (hr : M*η e^2 ≤ R)
    (hr' : R ≤ 1) (hd : 0 < D) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hm : C*(A+1)/D ≤ M) (hw : w ≤ A*e) :
    C*(w+e/R) ≤ D*Real.sqrt R := by
  obtain ⟨hp,hb⟩ := overlap_scale he hM hr
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right he.le hr') ha
  have h₂ : (w+e/R)*R ≤ (A+1)*e := by
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h₁,mul_le_mul_of_nonneg_right hw hp.le]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left h₂ hc,
    mul_le_mul_of_nonneg_left hb hd.le,mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hm) he.le]

abbrev lagData (h : Setup ip B m E b θ I) := lagConstants ip h.D h.J h.S.hI.le h.S.hY.le

def outerThreshold (h : Setup ip B m E b θ I) (C : ℝ) :=
  let a := lagData h
  max (max a.M (4*a.K/B.ρ)) (C*trackBound h.S a B.ρ*((Real.sqrt B.b*θ)⁻¹+1)/dampingRate B.b)

lemma threshold_one (h : Setup ip B m E b θ I) (C : ℝ) : 1 ≤ outerThreshold h C :=
  (lagData h).hM.trans (le_max_of_le_left (le_max_left _ _))

def remaining (P : Paths h l e σ) (t : ℝ) := P.z'.T-e*t

lemma outer_slope (j : VelocityBounds ip.rp.fc C) (P : Paths h l e σ)
    (hM : outerThreshold h C ≤ M) (ht : t ∈ Icc (θ/e) P.stop)
    (hr : M*η e^2 ≤ remaining P t) :
    tangent P t ≤ -dampingRate B.b*Real.sqrt (remaining P t) := by
  let c := lagData h
  have hc : max c.M (4*c.K/B.ρ) ≤ M := (le_max_left _ _).trans hM
  have hm := (threshold_one h C).trans hM
  have hp := P.param.1
  have hx := (P.times ht).2
  have hs := (P.since ht).2
  have hd : e*t ∈ Icc 0 (P.z'.T - M*η e^2) :=
    ⟨h.width.pos.le.trans hs,by unfold remaining at hr; linarith only [hr]⟩
  have hu := P.second.tracking c hc hd
  dsimp only at hu
  rw [mul_div_cancel_left₀ _ hp.ne'] at hu
  obtain ⟨_,hon,_,hf,_⟩ := hu
  have hh := entry_height P.second c hx
    ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) (sq_nonneg _)).trans hr)
  have hl := lower_damping P.second.hb.1 hon hh
  have ha := div_pos h.width.pos hp
  have hv := P.second.small_fields t (Ioc_subset_Icc_self hx)
  have hb := (at_lower (u := P.full.u t) j hon
    ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hv.1) hv.2).trans
      (mul_le_mul_of_nonneg_left hf (zero_le_one.trans j.one))
  rw [← mul_assoc] at hb
  have ht' : remaining P t ≤ 1 := (sub_le_self _ hd.1).trans P.second.time
  have h₁ := outer_absorption hp hm hr ht' (damping_pos P.second.hb.1)
    (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) h.width.pos.le))
    (mul_nonneg (zero_le_one.trans j.one) (trackBound_pos h.S c B.ρ).le)
    ((le_max_right _ _).trans hM) (exponential_entry P.second.hb.1 h.width.pos hp hs)
  have h₂ := (le_abs_self _).trans (hb.trans h₁)
  change 2*dampingRate B.b*Real.sqrt (remaining P t) ≤
    -slope ip ((chart ip).low (P.full.v t)) (P.full.v t) at hl
  change tangent P t - slope ip ((chart ip).low (P.full.v t)) (P.full.v t) ≤
    dampingRate B.b * Real.sqrt (remaining P t) at h₂
  linarith only [hl,h₂]

end FoldExit.Transport
