module

public import Solution.Quadrature.SpeedRemainder

@[expose] public section

/-! # Uniform coefficient comparisons on positive displacements -/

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

structure Step (d₀ : RangeData h) extends Point d₀ where
  pos : 0 < x

lemma Step.region (u : Step d₀) (hk : u.z.active k) : u.x ∈ Ioc 0 (width u.z k) :=
  ⟨u.pos,u.inside.2.trans (common_le u.z hk)⟩

abbrev Step.error (u : Step d₀) := u.precision

lemma Step.positive (u : Step d₀) : 0 < u.error := fine_pos p u.rank

lemma test_fine (d₀ : RangeData h) {u v : Trial h → D'} (hu : paired Trial.precision u v) :
    paired (fun z : Test d₀ => z.precision) (fun z => u z.toTrial) (fun z => v z.toTrial) :=
  restrict_pair hu Test.toTrial one_pos fun _ => by rw [one_mul]

lemma step_fine {u v : Test d₀ → D'} (hu : paired (fun z => z.precision) u v) :
    paired Step.error (fun i : Step d₀ => u i.z) (fun i => v i.z) :=
  restrict_pair hu (fun i : Step d₀ => i.z) one_pos fun _ => by rw [one_mul]

lemma step_curvature (J : Bounds d₀) :
    positivePair Step.error (fun u : Step d₀ => curvature u.z u.rank)
      (fun u => curvature u.z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  exact ⟨step_fine (test_fine d₀ (d.compare (sample_mean h (p.h+1)).1)),
    1/4,by norm_num,fun u => ⟨(J.density u.z u.rank).fold.1,(J.density u.z 0).fold.1⟩⟩

lemma step_cubic (d₀ : RangeData h) :
    paired Step.error (fun u : Step d₀ => cubicAt u.z u.rank) (fun u => cubicAt u.z 0) := by
  obtain ⟨d⟩ := clocks_exist h
  exact step_fine (test_fine d₀ (d.compare (sample_mean h (p.h+1)).2))

lemma step_length (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => u.x) (fun u => u.x) := by
  refine ⟨1,one_pos,fun u => ?_⟩
  have ht : ‖u.x‖ ≤ 1 := by rw [Real.norm_of_nonneg u.pos.le]; exact u.one J
  exact ⟨ht,ht,by rw [sub_self,norm_zero,one_mul]; exact u.positive.le⟩

end FoldExit.Quadrature
