module

public import Solution.Correction.TransientData

@[expose] public section

/-! # Decay of the frozen displacement and the full nonlinear increments -/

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

abbrev amplitude (H : Patch h) := 2*(2*fieldBound p B H.δ)

lemma amplitude_pos (H : Patch h) : 0 < amplitude H := by
  have := H.bound_pos
  unfold amplitude
  positivity

lemma Transient.bound (ht : Transient H n x Z) (hs : 0 ≤ t) :
    Sob p (order p) (offset p m n x Z t) (2*fieldBound p B H.δ) := by
  have hu := (H.frozen_zone ht.member ht.near ht.path hs).fields.fast
  have hv := (H.static_zone n ht.member ht.near).fields.fast
  rw [two_mul]
  exact sob_sub hu hv

lemma Transient.decay (ht : Transient H n x Z) (hs : 0 ≤ t) :
    Sob p (order p) (offset p m n x Z t) (fall (damping p B) t*amplitude H) := by
  have hm := ht.equation hs
  refine strong_decay h.W.slope hm ht.continuous (ht.bound le_rfl)
    (fun _ hs' => ht.bound hs'.1) ?_ (right_mem_Icc.mpr hs)
  intro s hs' D hd
  have hu := H.static_zone n ht.member ht.near
  have hv := H.frozen_zone ht.member ht.near ht.path hs'.1
  have he := hu.pure_formula hv h.W.region.fast (-damping p B)
  have hp := (hm.2.2 s hs').1
  rw [forcing_eq,← projCLM_eq_proj,← hp,← projCLM_eq_proj n (offset p m n x Z s),
    ← map_smul,← map_sub,projCLM_eq_proj,increment,offset,he]
  exact sob_proj (strong_product (H.shift hu hv) ip.rp.fc.fb.hL hd) n

theorem Patch.increment_bound (H : Patch h) (hf : regularOn φ h.R) :
    ∃ C > (0:ℝ), ∀ {n x Z}, Transient H n x Z → ∀ t ≥ (0:ℝ),
      Sob p (order p) (increment p φ m n x Z t) (fall (damping p B) t*C) := by
  obtain ⟨L,hL,hb⟩ := change_fast ip.rp.fc.fb.hL hf ip.hR_inc_pos.le
    h.W.region.cover (order p) H.bound_pos.le
  have ha := amplitude_pos H
  refine ⟨(L+1)*amplitude H,by positivity,?_⟩
  intro n x Z ht t hs
  have hu := H.static_zone n ht.member ht.near
  have hv := H.frozen_zone ht.member ht.near ht.path hs
  refine (hb hu.range hv.range.fast hu.fields.fast hu.fields.slow hv.fields.fast
    (ht.decay hs)).mono ?_
  linarith only [mul_pos (fall_pos (damping p B) t) ha]

lemma Patch.memory_decay (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z}, Transient H n x Z → ∀ t ≥ (0:ℝ),
      Sob p (order p) (memoryTrace p n (m.graph n) x Z t) (fall (damping p B) t*C) := by
  obtain ⟨C,hc,hu⟩ := H.increment_bound h.W.region.slow
  refine ⟨C,hc,?_⟩
  intro n x Z ht t hs
  rw [trace_eq]
  exact sob_proj (sob_Q (hu ht t hs)) n

end FoldExit.Correction
