module

public import Solution.ExitData.GraphAction

@[expose] public section

/-! # Reaction derivatives, graph projection, and forcing at the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}

abbrev factor (φ : Reaction) (z : Test d₀) (k : ℕ) :=
  react p φ 0 (shapeAt ip k (stage z k)) (stage z k).v

lemma contact_multiplier (d₀ : RangeData h) (hf : regularOn φ h.R) :
    SmoothPair p Test.rate (fun z : Test d₀ => factor φ z z.n) (fun z => factor φ z 0) := by
  have hr := h.W.region
  have he (z : Test d₀) (k) :=
    (contact_equilibrium (input_red h.H k z.member)).range hr
  constructor
  · obtain ⟨A,hA,ha⟩ := h.shapes 0
    obtain ⟨M,hM,hm⟩ := tame_reaction ip.rp.fc.fb.hL hf 0 ip.hR_inc_pos.le hr.cover
    obtain ⟨L,hL,hl⟩ := field_lip ip.rp.fc.fb.hL hf ip.hR_inc_pos.le hr.cover 0 hA.le
    obtain ⟨C,hC,hb⟩ := trial_data h 0
    have hv (z : Test d₀) (k) : ‖factor φ z k‖ ≤ M*(1+A) :=
      (hm (he z k).small (he z k).fast (he z k).slow (ha k _ z.member).fast
        (ha k _ z.member).slow).norm
    refine pair_of (mul_pos (one_pos.trans_le hM) (add_pos one_pos hA))
      (fun z => ⟨hv z z.n,hv z 0⟩) (mul_pos hL hC) ?_
    intro z
    have hg := hb z.toTrial
    have ht := hl (he z z.n) (he z 0) (ha z.n _ z.member) (ha 0 _ z.member) ⟨hg.fast,hg.slow⟩
    rw [norm_sub_rev,mul_assoc]
    exact ht.norm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fine_le _ _) hC.le) hL.le)
  apply regular_of
  intro j
  obtain ⟨A,hA,ha⟩ := h.shapes j
  obtain ⟨M,hM,hm⟩ := tame_reaction ip.rp.fc.fb.hL hf j ip.hR_inc_pos.le hr.cover
  exact ⟨M*(1+A),mul_pos (one_pos.trans_le hM) (add_pos one_pos hA),fun z =>
    hm (he z 0).small (he z 0).fast (he z 0).slow (ha 0 _ z.member).fast (ha 0 _ z.member).slow⟩

abbrev partialE (z : Test d₀) (k : ℕ) :=
  F₁ p k (shapeAt ip k (stage z k)) (stage z k).v

abbrev partialU (z : Test d₀) (k : ℕ) :=
  fderiv ℝ (fun u => FoldExit.F p k 0 u (stage z k).v) (shapeAt ip k (stage z k))

lemma partialE_eq (z : Test d₀) (k : ℕ) : partialE z k = proj k (factor (de p.f) z k) := by
  rw [partialE,F₁,deriv_F_e ip.rp.fc.fb.hL k (tangents h k z.member).safe]
  rfl

lemma partialU_eq (z : Test d₀) (k : ℕ) (u : X) :
    partialU z k u = proj k (specMul p (factor (dx p.f) z k) u) := by
  rw [partialU,fderiv_F_u_eq_mulX ip.rp.fc.fb.hL k (tangents h k z.member).safe,mul_eq ip.rp.fc.fb.hL]
  rfl

lemma partialE_pair (d₀ : RangeData h) :
    SmoothPair p Test.rate (fun z : Test d₀ => partialE z z.n) (fun z => partialE z 0) := by
  have hh := (contact_multiplier d₀ (h.W.region.fast.partial (0,0,1))).project (test_floor d₀)
  exact hh.congr (fun z => (partialE_eq z z.n).symm) fun z => by rw [partialE_eq,proj_zero]

lemma partialU_pair (hu : SmoothPair p Test.rate U₁ U₂) :
    SmoothPair p Test.rate (fun z : Test d₀ => partialU z z.n (U₁ z))
      (fun z => partialU z 0 (U₂ z)) := by
  have hh := contact_multiplier d₀ (h.W.region.fast.partial (1,0,0))
  refine ((hh.product hu ip.rp.fc.fb.hL).project (test_floor d₀)).congr
    (fun z => (partialU_eq z z.n _).symm) ?_
  intro z
  rw [partialU_eq,proj_zero]

abbrev load (z : Test d₀) (k : ℕ) := forcingAt p k (chart ip k) (stage z k)

lemma load_pair (d₀ : RangeData h) :
    SmoothPair p Test.rate (fun z : Test d₀ => load z z.n) (fun z => load z 0) :=
  (partialE_pair d₀).sub (terminal_pair d₀)

end FoldExit.ExitData
