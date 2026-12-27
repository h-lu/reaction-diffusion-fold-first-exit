module

public import Solution.History.ResponseIntegral

public section

/-! # Extending the third coefficient bound to all ranks and all smaller radii -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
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
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)
variable {L₁ L₂ : ℝ → X →L[ℝ] X}

lemma third_crude (hf : expansion p B m standardAiry f E') :
    ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, size (f n x-f 0 x) ≤ C := by
  obtain ⟨A,hA,ha⟩ := Estimate.expansion_bound hf
  have hb (k) (x) (hx : x ∈ ball p B) : size (f k x) ≤ A := by
    let t := terms p k B m standardAiry f x
    have ht : t.bound ≤ A := (ha k x hx).1
    change size t.E3 ≤ A
    unfold Terms.bound at ht
    linarith only [ht,Estimate.nonneg t.E0,Estimate.nonneg t.E2,Estimate.nonneg t.Elog]
  exact ⟨A+A,add_pos hA hA,fun n x hx =>
    (Estimate.sub_triangle _ _).trans (add_le_add (hb n x hx) (hb 0 x hx))⟩

lemma eventual_test (d₀ : RangeData h) :
    ∀ᶠ n in atTop, Leakage.Large p n ∧ Correction.scale p n ≤ d₀.threshold := by
  have hl := ip.rp.fc.fb.hL
  filter_upwards [Leakage.large_eventually hl,small_tail hl d₀.pos 0] with n hn ht
  simp only [zero_add,pow_zero,pow_one,div_one,mul_one] at ht
  exact ⟨hn,(one_div_le_one_div_of_le (q_pos p n)
    (by simpa using pow_le_pow_right₀ (q_ge_one p n) h.hh)).trans ht⟩

theorem all_ranks (J : Bounds d₀) (Q : Selection h f)
    (hf : expansion p B m standardAiry f E')
    (hr : r ≤ min B.r (min b d₀.patch.d)) (hd : δ ≤ min B.δ (min b d₀.patch.d)) :
    Upper.thirdRate p ⟨B.b,B.ρ,r,δ⟩ f := by
  obtain ⟨A,hA,ha⟩ := third_crude hf
  obtain ⟨C,hC,hc⟩ := third_error J Q hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_test d₀)
  let B' : Box := ⟨B.b,B.ρ,r,δ⟩
  let err := fun (n : ℕ) (x : ball p B') => size (f n x.val-f 0 x.val)
  let step := fun (n : ℕ) (_ : ball p B') => Correction.scale p n
  have hx (x : ball p B') : x.val ∈ ball p B :=
    ⟨x.property.1,x.property.2.1.trans (le_min_iff.mp hr).1,x.property.2.2.trans (le_min_iff.mp hd).1⟩
  suffices ∃ M > (0:ℝ), ∀ n > 0, ∀ i, err n i ≤ M*step n i by
    obtain ⟨M,hM,hm⟩ := this
    refine ⟨M,hM,fun n hn x hx' => ?_⟩
    rw [div_eq_mul_one_div]
    exact hm n hn ⟨x,hx'⟩
  refine pad_ranks (N:=N) p p.h hA hC (fun n _ x => ha n x.val (hx x)) (fun _ _ _ => le_rfl) ?_
  intro n hn _ x
  have hv : tiny p B.b (min b d₀.patch.d) x.val :=
    ⟨x.property.2.1.trans (le_min_iff.mp hr).2,x.property.2.2.trans (le_min_iff.mp hd).2⟩
  exact hc ⟨⟨n,x.val,(hN n hn).1,hx x,tiny_mono hv (min_le_left _ _)⟩,
    tiny_mono hv (min_le_right _ _),(hN n hn).2⟩

theorem finite_correction (F : Upper.Context h) : finiteCorrection h := by
  intro f hs E' _ hf
  obtain ⟨Q⟩ := selection_exists h hs
  obtain ⟨d⟩ := range_exists F
  obtain ⟨J⟩ := bounds_exist F d
  exact ⟨min b d.patch.d,lt_min h.near.pos d.patch.pos,fun _ hr _ hd => all_ranks J Q hf hr hd⟩

theorem comparison (ha : admissible p) : small p (FoldExit.comparison p) :=
  comparison_of_correction ha (fun _ F _ _ => finite_correction F)

end FoldExit.History
