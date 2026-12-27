module

public import Solution.Alignment.VelocityCone
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Uniform velocity estimates up to each individual stopping time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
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
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}

lemma tube_of_entry (q : Entry S J q₀ n e x z r) (he : e < ip.R_inc) (hθ : 0 < θ)
    (ht : t ∈ Icc 0 r.t) (hs : θ ≤ e*t) (hy : 1 ≤ Y) (hc : tubeCost S θ ≤ Y) :
    Tube ip n e (r.u t) (r.v t) Y := by
  obtain ⟨hu,hv⟩ := q.stopped.small _ ht
  have ha : |avg (r.u t)| < D.R :=
    ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans_lt hu).trans_le S.hRD
  exact ⟨⟨q.he.1,he⟩,(entry_domain q ht).1,(q.small_fields t ht).1,
    (q.small_fields t ht).2,D.graph n ha (hv.trans_le S.hRD),
    (entry_distance q hθ ht hs).trans (mul_le_mul_of_nonneg_right hc q.he.1.le),hy⟩

lemma velocity_regular (h : Setup ip B m E b θ I) :
    ∃ M > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let r := m.run n e x
      ∀ t ∈ Icc 0 r.t, θ ≤ e*t → ∀ W : X, lap p (r.u t) (W-F p n e (r.u t) (r.v t)) →
        Sob p 8 W M := by
  obtain ⟨C,hc,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (8+2)
  obtain ⟨L,hl,hf⟩ := h.W.region.source 8
  refine ⟨C+L*(1+C),by positivity,?_⟩
  intro n x hx e he r t ht hs W hW
  have hr := actual_range h.H h.W.region h.heR hx he ht
  have hu := hb n _ hx e he t ht hs
  have hd := hf n hr.small hr.fast hr.slow (hu.drop (by decide))
  have hy := sob_add (lap_estimate hu.fast hW) hd.fast
  rwa [sub_add_cancel] at hy

structure NormalMotion (p : Model) (n : ℕ) (e : ℝ) (r : Run) (t Y : ℝ)
    extends Motion p n e r t Y where
  size : ‖U‖ ≤ Y
  fluct : ‖Q U‖ ≤ speedAt p n e r t/2

def regularMotion (p : Model) (n : ℕ) (e : ℝ) (r : Run) (s Y : ℝ) :=
  ∀ t ∈ Icc s r.t, Nonempty (NormalMotion p n e r t Y)

lemma motions (h : Setup ip B m E b θ I) (H : OperatorWindow ip) :
    ∃ Y ≥ (1:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 E →
      ∀ n, ∀ x ∈ ball p B, ∀ s, θ/e ≤ s → ∀ δ, Ramp p B n e (m.run n e x) s δ →
        regularMotion p n e (m.run n e x) s Y := by
  obtain ⟨M,hm,hb⟩ := velocity_regular h
  let Y := max 1 (max (tubeCost h.S θ) (max M (H.V*(1+θ⁻¹))))
  have hy : 1 ≤ Y := le_max_left _ _
  refine ⟨Y,hy,?_⟩
  filter_upwards [cone_scale H Y M,Ioo_mem_nhdsGT H.hE,Ioo_mem_nhdsGT ip.hR_inc_pos,
    Ioo_mem_nhdsGT (half_pos h.width.pos)] with e j hv hr he he' n x hx s hs δ q t ht
  have hl := hs.trans ht.1
  have ht' : t ∈ Ioc 0 (m.run n e x).t := ⟨(div_pos h.width.pos he'.1).trans_le hl,ht.2⟩
  have hd := (div_le_iff₀' he'.1).mp hl
  have hh : 2 ≤ t := le_trans ((le_div_iff₀ he'.1).mpr (by linarith only [he.2])) hl
  have ha := h.H.entry n x hx e he'
  obtain ⟨u⟩ := entry_motion ha H hv.2 ht' hh h.width.pos hd (Y := Y)
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hw := hb n x hx e he' t (Ioc_subset_Icc_self ht') hd _ u.lapU
  have hu := tube_of_entry ha hr.2 h.width.pos (Ioc_subset_Icc_self ht') hd hy
    (le_max_of_le_right (le_max_left _ _))
  exact ⟨⟨u,hw.norm.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    hu.cone j (q.speed t ht) u.lapU hw⟩⟩

end FoldExit.Alignment
