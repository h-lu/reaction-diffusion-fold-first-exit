module

public import Solution.History.PathDrift

public section

/-! # The linearized transverse operators on arbitrary smooth directions -/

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

lemma operator_formula (J : Bounds d₀) (i : Past d₀) (k : ℕ) (w : X) :
    D.op i.z k i.t w =
      let v := proj k (specMul p (stateM D (dx p.f) i k) w)
      v - avg v • stateT D i k := by
  rw [← path_derivative D J]
  rfl

lemma reindex {Y Z : Past d₀ → X} (hu : SmoothPair p Past.cost Y Z) (g : ι → Past d₀) :
    SmoothPair p (fun i => (g i).cost) (fun i => Y (g i)) (fun i => Z (g i)) :=
  ⟨restrict_pair hu.pair g one_pos (fun _ => by rw [one_mul]),restrict_regular hu.full g⟩

theorem op_compare (J : Bounds d₀) (g : ι → Past d₀) (hw : regularFamily p V₂) :
    SmoothPair p (fun i => (g i).cost)
      (fun i => D.op (g i).z (g i).rank (g i).t (V₂ i))
      (fun i => D.op (g i).z 0 (g i).t (V₂ i)) := by
  have hM := reindex (path_multiplier D J (h.W.region.fast.partial (1,0,0))) g
  have hs : CoeffError.floor p (fun i => (g i).rank) (fun i => (g i).cost) p.h :=
    fun i => (g i).rate_le
  have hv := (hM.product (repeat_pair hM.pair.nn hw) ip.rp.fc.fb.hL).project hs
  refine (hv.sub ((reindex (path_tangent D J) g).smul hv.avg)).congr ?_ ?_
  · intro i
    rw [operator_formula D J (g i)]
  intro i
  rw [operator_formula D J (g i),proj_zero]

lemma op_regular (J : Bounds d₀) (j : ℕ) :
    ∃ L > (0:ℝ), ∀ i : Past d₀, ∀ {w : X} {A : ℝ}, Sob p j w A →
      Sob p j (D.op i.z 0 i.t w) (L*A) := by
  obtain ⟨M,hM,hm⟩ := (path_multiplier D J (h.W.region.fast.partial (1,0,0))).full j
  obtain ⟨K,hK,hk⟩ := (path_tangent D J).full j
  have := cost_pos p j
  refine ⟨(1+K)*(cost p j*M),by positivity,?_⟩
  intro i w A hw
  have hv := sob_proj (strong_product (Convolution.controls.of_sob (hm i))
    ip.rp.fc.fb.hL hw) 0
  rw [operator_formula D J i]
  refine (sob_sub hv (sob_smul (hk i) _)).mono ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((average_le _).trans hv.norm) (zero_le_one.trans hK))).trans_eq ?_
  ring

end FoldExit.History
