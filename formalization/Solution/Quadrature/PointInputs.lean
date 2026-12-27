module

public import Solution.Quadrature.CommonSegment

public section

/-! # Comparison data at every common displacement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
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
variable {J : Bounds d₀}

lemma Point.one (u : Point d₀) (J : Bounds d₀) : u.x ≤ 1 :=
  u.inside.2.trans ((common_le u.z (Or.inr rfl)).trans (J.extent u.z 0).2)

lemma point_floor (d₀ : RangeData h) : CoeffError.floor p (Point.rank (d₀ := d₀)) Point.precision (p.h+1) :=
  fun _ => le_rfl

lemma point_coord (J : Bounds d₀) :
    paired Point.precision (fun u : Point d₀ => u.coord u.rank) (fun u => u.coord 0) := by
  have hm := mean_pair h
  have hu : paired Point.precision (fun u : Point d₀ => u.x) (fun u => u.x) := by
    refine ⟨1,one_pos,?_⟩
    intro u
    have ht : ‖u.x‖ ≤ 1 := by rw [Real.norm_of_nonneg u.inside.1]; exact u.one J
    refine ⟨ht,ht,?_⟩
    rw [sub_self,norm_zero,one_mul]
    exact ((point_floor d₀).pos u).le
  have he (u : Point d₀) : u.z.toTrial.precision ≤ 1*u.precision := by rw [one_mul]
  exact (restrict_pair hm (fun u : Point d₀ => u.z.toTrial) one_pos he).add hu

lemma point_inputs (J : Bounds d₀) : Inputs ip.rp.fc.fb.gp Point.precision
    (fun u : Point d₀ => u.coord u.rank) (fun u => u.coord 0)
    (fun u => u.slow u.rank) (fun u => u.slow 0) := by
  obtain ⟨d⟩ := clocks_exist h
  have hi := sample_inputs h (p.h+1)
  let g := fun u : Point d₀ => d.sample u.z.toTrial
  have hv := d.compare (sample_fields h (p.h+1))
  have he (u : Point d₀) : u.z.toTrial.precision ≤ 1*u.precision := by rw [one_mul]
  exact ⟨(point_coord J).pair (restrict_pair hv (fun u : Point d₀ => u.z.toTrial)
    one_pos he),fun u => hi.left (g u),fun u => hi.right (g u),restrict_regular hi.full g⟩

end FoldExit.Quadrature
