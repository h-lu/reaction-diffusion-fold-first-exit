module

public import Solution.Correction.PairProducts

@[expose] public section

/-! # Uniform comparison of linear equations along the two reduced paths -/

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

structure OnPatch (H : Patch h) (n : ℕ) (x : Input) (t : ℝ) : Prop where
  member : x ∈ ball p B
  near : tiny p B.b H.d x
  time : t ∈ Icc 0 H.d

lemma OnPatch.zone (a : OnPatch H n x t) (j : ℕ) :
    Zone h H.δ (fastPath ip m j x t) (slowPath p m j x t) :=
  H.reduced_zone j a.member a.near a.time

lemma OnPatch.root (a : OnPatch H n x t) (j : ℕ) :
    AtRoot ip j (slowPath p m j x t) := H.root j a.member a.time

abbrev field (ip : IncomingParams p) (φ : Reaction) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  react p φ 0 (fastPath ip m n x t) (slowPath p m n x t)

lemma below_error (he : errorWeight p m n x t ≤ ε) : scale p n ≤ ε :=
  (le_add_of_nonneg_left (show 0 ≤ distance p m n x t from norm_nonneg _)).trans he

lemma Patch.pair_field (H : Patch h) (hf : regularOn φ h.R) :
    ∃ A > (0:ℝ), ∀ {n x t ε}, OnPatch H n x t → errorWeight p m n x t ≤ ε →
      Smooth p ε (field ip φ m n x t) (field ip φ m 0 x t) A := by
  obtain ⟨A,ha,hs⟩ := H.smooth_field hf
  obtain ⟨C,hc,hg⟩ := H.local_reaction_gap hf
  refine ⟨A+C,by positivity,?_⟩
  intro n x t ε a he
  have hb := le_add_of_nonneg_right (a := A) hc.le
  refine ⟨(hs (a.zone n)).mono hb,(hs (a.zone 0)).mono hb,?_⟩
  exact (hg n x a.member a.near t a.time).trans
    (mul_le_mul (le_add_of_nonneg_left ha.le) he (error_pos _ _ _ _ _).le (add_pos ha hc).le)

lemma Patch.pair_inverse (H : Patch h) (hc : 0 < C) :
    ∃ L > (0:ℝ), ∀ {n x t ε w w' y y'}, OnPatch H n x t → errorWeight p m n x t ≤ ε →
      Linear p n (field ip (dx p.f) m n x t) w y →
      Linear p 0 (field ip (dx p.f) m 0 x t) w' y' →
      Rough p ε y y' C → Weak p ε w w' L := by
  obtain ⟨A,ha,hu⟩ := H.pair_field (h.W.region.fast.partial (1,0,0))
  obtain ⟨K,hk,hb⟩ := H.gain le_rfl
  refine ⟨_,inverseCost_pos p h.W.slope hk ha hc,?_⟩
  intro n x t ε w w' y y' a he hl hl' hy
  exact inverse_estimate ip.rp.fc.fb.hL h.hh h.W.slope (H.damped (a.zone n)) hl hl'
    (below_error he) (hu a he) hy (hb (a.zone n) hl hy.left) (hb (a.zone 0) hl' hy.right)

abbrev tangent (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input) (t : ℝ) :=
  lowerD ip.rp.fc n (slowPath p m n x t)

lemma Patch.pair_tangent (H : Patch h) (hc : 0 < C) :
    ∃ L > (0:ℝ), ∀ {n x t ε w w'}, OnPatch H n x t → errorWeight p m n x t ≤ ε →
      proj n w = w → Rough p ε w w' C →
      Weak p ε (tangent ip m n x t w) (tangent ip m 0 x t w') L := by
  obtain ⟨A,ha,hu⟩ := H.pair_field (h.W.region.fast.partial (0,1,0))
  obtain ⟨L,hL,hl⟩ := H.pair_inverse (productCost_pos p ha hc)
  refine ⟨L,hL,?_⟩
  intro n x t ε w w' a he hp hw
  exact hl a he ((a.root n).linear hp) ((a.root 0).linear (proj_zero w'))
    (rough_mul ip.rp.fc.fb.hL (hu a he) hw)

end FoldExit.Correction
