module

public import Solution.Correction.FrozenGap

public section

/-! # The weak memory estimate including the projected slow forcing -/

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

lemma Patch.trace_gap (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      ∀ t ≥ (0:ℝ), weak p (order p)
        (memoryTrace p 0 (m.graph 0) x Z' t-memoryTrace p n (m.graph n) x Z t) ≤
          fall (damping p B) t*(scale p n*C) := by
  obtain ⟨M,hM,hm⟩ := H.remainder_bound h.W.region.slow
  obtain ⟨L,hL,hl⟩ := H.frozen_gap
  obtain ⟨A,hA,ha⟩ := H.multiplier (h.W.region.slow.partial (1,0,0))
  refine ⟨A*L+M,by positivity,?_⟩
  intro n x Z Z' hz hz' t ht
  have he := rectangle hz hz' ht h.W.region.slow 0
  rw [flat_zero,sub_zero,zero_smul,sub_zero] at he
  rw [trace_eq,trace_eq,proj_zero,← Q_project,← QCLM_eq_Q,← QCLM_eq_Q,← map_sub,QCLM_eq_Q,he]
  have hc := ha (H.frozen_zone hz.member hz.near hz.path ht)
    (H.frozen_zone hz.member hz.near hz'.path ht)
  have hf := (hc.apply ip.rp.fc.fb.hL le_rfl (deltaY p m n x Z Z' t)).trans
    (mul_le_mul_of_nonneg_left (hl hz hz' t ht) hA.le)
  exact (weak_Q _ _ _).trans ((weak_add _ _ _ _).trans
    ((add_le_add hf (hm hz hz' t ht)).trans_eq (by ring)))

theorem Patch.memory_gap (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      IntegrableOn (memoryTrace p n (m.graph n) x Z) (Ici 0) →
      IntegrableOn (memoryTrace p 0 (m.graph 0) x Z') (Ici 0) →
      weak p (order p) (memoryValue p 0 (m.graph 0) x Z'-memoryValue p n (m.graph n) x Z) ≤
        scale p n*C := by
  obtain ⟨K,hK,hb⟩ := H.trace_gap
  have hg : 0 < damping p B := h.W.slope
  refine ⟨2/damping p B*K,by positivity,?_⟩
  intro n x Z Z' hz hz' hi hi'
  rw [memoryValue,memoryValue,← integral_sub hi' hi]
  exact (fall_bound hg (hi'.sub hi) (lower p (order p+2))
    (hb hz hz')).trans_eq (by ring)

end FoldExit.Correction
