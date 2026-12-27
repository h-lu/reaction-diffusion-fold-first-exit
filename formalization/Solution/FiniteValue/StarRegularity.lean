module

public import Solution.FiniteValue.ModeSummation

public section

/-! # Uniform spatial regularity of the full finite part -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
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
variable {d₀ : RangeData h}

lemma approx_regular (F : Upper.Context h) (Q : Selection h f) (d₀ : RangeData h) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ z : Test d₀, ∀ r ∈ Ioc 0 (B.b/4),
      Sob p j (approx Q z.toTrial 0 r) (A*logWeight r) := by
  obtain ⟨K,hK,hb⟩ := segment_growth d₀.slice j
  obtain ⟨C,hC,hv⟩ := (residue_comparison F).2 j
  have hc := one_pos.trans_le hC
  refine ⟨K+C,add_pos hK hc,?_⟩
  intro z r hr
  have ht : z.finish-r ∈ Ico d₀.start z.finish :=
    ⟨(d₀.slice.stop.trans d₀.patch.time).trans (by linarith only [hr.2,z.endpoints.1]),
      sub_lt_self _ hr.1⟩
  have hu := hb (z.ready.segment Q (Or.inr rfl)) _ ht
  rw [sub_sub_cancel] at hu
  refine (sob_sub hu (sob_smul (hv z.toTrial) (Real.log r))).mono ?_
  rw [add_mul,mul_comm C]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hc.le)

theorem star_regular (F : Upper.Context h) (Q : Selection h f) (d₀ : RangeData h) :
    regularFamily p (fun z : Test d₀ => star Q z.toTrial 0) := by
  have hd : 0 < B.b/4 := by linarith only [h.H.hb.1]
  have hc : min (B.b/4) 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min hd one_pos,min_le_right _ _⟩
  have he : Ioc 0 (min (B.b/4) 1) ⊆ Ioc 0 (B.b/4) :=
    fun _ hr => ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  refine regular_limit (y := fun (z : Test d₀) r => approx Q z.toTrial 0 r) ip.rp.fc.fb.hL hc
    (constant_pos F).le (fun z r hr => approximation F Q _ (Or.inr rfl) (he hr)) ?_
  intro j
  obtain ⟨A,hA,hb⟩ := approx_regular F Q d₀ j
  exact ⟨A,hA,fun z r hr => hb z r (he hr)⟩

end FoldExit.FiniteValue
