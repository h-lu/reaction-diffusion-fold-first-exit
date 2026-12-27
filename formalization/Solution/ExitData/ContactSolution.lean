module

public import Solution.ExitData.ContactMultipliers

@[expose] public section

/-! # Smoothness of the stable solution at contact -/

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

abbrev transform (z : Test d₀) (k : ℕ) :=
  transOp p ip.rp.fc.fb.hL ip.rp.fc.fb.gp k (mean z k) (stage z k).v

abbrev solution (z : Test d₀) (k : ℕ) := stableValue ip.rp.fc k (stage z k)

abbrev forcing (z : Test d₀) (k : ℕ) (w : X) :=
  transform z k (load z k+partialU z k w)

lemma solution_data (z : Test d₀) (k : ℕ) :
    avg (solution z k) = 0 ∧ lap p (solution z k) (-forcing z k (solution z k)) := by
  have hr := input_red h.H k z.member
  obtain ⟨ha,hv⟩ := hr.contact_domain
  exact (solveStableNeg1_invQ ip.rp.fc.fb.hL ip.rp.fc.fb.gp k ha hv hr.contact_forcing.1).2

lemma solution_size (d₀ : RangeData h) :
    ∃ A > (0:ℝ), ∀ z : Test d₀, ‖solution z z.n‖ ≤ A ∧ ‖solution z 0‖ ≤ A := by
  obtain ⟨A,hA,hb⟩ := (load_pair d₀).pair
  have := mu_pos ip.rp.fc.fb.hL one_pos
  let C := 2*(1+(9/4)*(μ p 1)⁻¹)*A
  have hf (z : Test d₀) (k : ℕ) (hw : ‖load z k‖ ≤ A) : ‖solution z k‖ ≤ C := by
    obtain ⟨ha,hv⟩ := (input_red h.H k z.member).contact_domain
    exact (solveStableNeg1_bound ip.rp.fc.fb.hL ip.rp.fc.fb.gp k ha hv _).trans
      (mul_le_mul_of_nonneg_left ((norm_invQCLM_le _ _).trans hw) (by positivity))
  exact ⟨C,by unfold C; positivity,fun z => ⟨hf z z.n (hb z).1,hf z 0 (hb z).2.1⟩⟩

lemma forcing_gain (d₀ : RangeData h) (j : ℕ) (hA : 0 < A) :
    ∃ K > (0:ℝ), ∀ z : Test d₀, ∀ w, Sob p j w A → Sob p j (forcing z 0 w) K := by
  obtain ⟨M,hM,hm⟩ := (contact_multiplier d₀ (h.W.region.fast.partial (1,0,0))).full j
  obtain ⟨C,hC,hc⟩ := (load_pair d₀).full j
  obtain ⟨L,hL,hl⟩ := smooth_null h j
  let D := C+cost p j*M*A
  have hd : 0 < D := add_pos (one_pos.trans_le hC)
    (mul_pos (mul_pos (cost_pos _ _) (one_pos.trans_le hM)) hA)
  refine ⟨D+D*L,by positivity,?_⟩
  intro z w hw
  have hy : Sob p j (load z 0+partialU z 0 w) D := by
    rw [partialU_eq,proj_zero]
    exact sob_add (hc z) (strong_product (Convolution.controls.of_sob (hm z)) ip.rp.fc.fb.hL hw)
  have hh : |avg (load z 0+partialU z 0 w)| ≤ D := (average_le _).trans hy.norm
  exact sob_sub hy ((sob_smul (hl 0 _ z.member) _).mono (mul_le_mul_of_nonneg_right hh hL.le))

lemma solution_regular (d₀ : RangeData h) :
    regularFamily p (fun z : Test d₀ => solution z 0) := by
  apply regular_of
  intro j
  induction j with
  | zero =>
    obtain ⟨A,hA,hb⟩ := solution_size d₀
    exact ⟨A,hA,fun z => sob_zero.mpr (hb z).2⟩
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨K,hK,hb⟩ := forcing_gain d₀ j hA
    exact ⟨A+K,by positivity,fun z =>
      (lap_gain (solution_data z 0).2 (ha z) (hb z _ (ha z))).drop (by omega)⟩

end FoldExit.ExitData
