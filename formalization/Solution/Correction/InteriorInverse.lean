module

public import Solution.Correction.InteriorFields

public section

/-! # High spatial orders for a uniformly damped inverse -/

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
variable {P' : ℝ → X}

lemma linear_regular (p : Model) (j : ℕ) (hL : 0 < p.L) (hg : 0 < γ) (ha : 0 < A) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {u w y : X} {C : ℝ}, Linear p n u w y →
      Convolution.controls p 0 (u-flat (-γ)) (γ/4) → Sob p j u A →
      Sob p j y C → Sob p j w (K*C) := by
  induction j with
  | zero =>
    obtain ⟨K,hK,hb⟩ := linear_gain p 0 hL hg (mul_pos (cost_pos p 0) ha)
    exact ⟨K,hK,fun hl hc hu hy => hb hl hc (Convolution.controls.of_sob hu) (shifted_of hy)⟩
  | succ j ih =>
    obtain ⟨K,hK,hb⟩ := ih
    have := cost_pos p j
    refine ⟨K+cost p j*A*K+1,by positivity,?_⟩
    intro n u w y C hl hc hu hy
    have hi := Nat.le_succ j
    have hw := hb hl hc (hu.drop hi) (hy.drop hi)
    exact (hl.gain hL (Convolution.controls.of_sob (hu.drop hi)) hw (shifted_of hy)
      (by omega)).mono (by ring_nf; exact le_rfl)

lemma Slice.inverse (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {n x t w y C}, OnPatch H n x t → a ≤ t →
      Linear p n (field ip (dx p.f) m n x t) w y → Sob p j y C → Sob p j w (K*C) := by
  obtain ⟨A,hA,hu⟩ := ha.field_regular (h.W.region.fast.partial (1,0,0)) j
  obtain ⟨K,hK,hb⟩ := linear_regular p j ip.rp.fc.fb.hL h.W.slope hA
  refine ⟨K,hK,?_⟩
  intro n x t w y C r ht hl hy
  exact hb hl (control_drop (H.damped (r.zone n)) (Nat.zero_le _)) (hu r ht n) hy

lemma Slice.tangent (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {n x t w C}, OnPatch H n x t → a ≤ t → proj n w = w → Sob p j w C →
      Sob p j (Correction.tangent ip m n x t w) (K*C) := by
  obtain ⟨A,hA,hu⟩ := ha.field_regular (h.W.region.fast.partial (0,1,0)) j
  obtain ⟨K,hK,hb⟩ := ha.inverse j
  have := cost_pos p j
  refine ⟨K*(cost p j*A),by positivity,?_⟩
  intro n x t w C r ht hp hw
  rw [mul_assoc]
  exact hb r ht ((r.root n).linear hp)
    (strong_product (Convolution.controls.of_sob (hu r ht n)) ip.rp.fc.fb.hL hw)

lemma Slice.drift (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {n x t w C}, OnPatch H n x t → a ≤ t → proj n w = w → Sob p j w C →
      Sob p j (driftAt ip m n x t w) (K*C) := by
  obtain ⟨A,hA,hu⟩ := ha.field_regular (h.W.region.slow.partial (1,0,0)) j
  obtain ⟨L,hl,hv⟩ := ha.field_regular (h.W.region.slow.partial (0,1,0)) j
  obtain ⟨K,hK,hy⟩ := ha.tangent j
  have := cost_pos p j
  refine ⟨cost p j*A*K+cost p j*L,by positivity,?_⟩
  intro n x t w C r ht hp hw
  rw [r.drift,row,add_mul,mul_assoc]
  exact sob_proj (sob_Q (sob_add
    (strong_product (Convolution.controls.of_sob (hu r ht n)) ip.rp.fc.fb.hL (hy r ht hp hw))
    (strong_product (Convolution.controls.of_sob (hv r ht n)) ip.rp.fc.fb.hL hw))) n

end FoldExit.Correction
