module

public import Solution.Correction.RectangleSource

public section

/-! # A weak exponentially decaying difference of frozen displacements -/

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

lemma unrestricted (hm : mild p n 1 0 (Icc 0 T) w V U) : mild p 0 1 0 (Icc 0 T) w V U :=
  ⟨hm.1,hm.2.1,fun t ht => ⟨proj_zero _,(hm.2.2 t ht).2⟩⟩

lemma Patch.start_gap (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      weak p (order p) (deltaY p m n x Z Z' 0) ≤ scale p n*C := by
  obtain ⟨K,hK,hk⟩ := H.initial_gap
  refine ⟨fieldBound p B H.δ+K,add_pos H.bound_pos hK,?_⟩
  intro n x Z Z' hz hz'
  have hu := (H.frozen_zone hz'.member hz'.near hz'.path (le_refl (0:ℝ))).fields.fast
  have he : deltaY p m n x Z Z' 0 = high n (Z' 0) -
      (equilibrium p m 0 x-equilibrium p m n x) := by
    rw [deltaY,offset,offset,hz.path.1.1,hz'.path.1.1,proj_zero,high]
    abel
  rw [he,mul_add]
  exact (weak_sub _ _ _ _).trans
    (add_le_add (tail_weak h.hh hu n) (hk n x hz.member hz.near).1)

theorem Patch.frozen_gap (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      ∀ t ≥ (0:ℝ), weak p (order p) (deltaY p m n x Z Z' t) ≤
        fall (damping p B) t*(scale p n*C) := by
  obtain ⟨M,hM,hu⟩ := H.remainder_bound h.W.region.fast
  obtain ⟨L,hL,hl⟩ := H.start_gap
  have hg : 0 < damping p B := h.W.slope
  refine ⟨2*(L+2/damping p B*M),by positivity,?_⟩
  intro n x Z Z' hz hz' t ht
  have hp := scale_pos p n
  have hm := Incoming.mild_sub (hz'.equation ht) (unrestricted (hz.equation ht))
  refine (weak_decay hg (show 0 ≤ scale p n*M by positivity) hm
    (hz'.continuous.sub hz.continuous) (hl hz hz') ?_ (right_mem_Icc.mpr ht)).trans_eq (by ring)
  intro s hs
  rw [forcing_eq,forcing_eq,proj_zero,rectangle hz hz' hs.1 h.W.region.fast,add_comm]
  refine (weak_add _ _ _ _).trans (add_le_add (hu hz hz' _ hs.1) ?_)
  have hd := H.shift (H.frozen_zone hz.member hz.near hz.path hs.1)
    (H.frozen_zone hz.member hz.near hz'.path hs.1)
  exact hd.apply ip.rp.fc.fb.hL le_rfl _

end FoldExit.Correction
