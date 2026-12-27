module

public import Solution.Sampling.FieldPattern

public section

/-! # Admissibility and the time curvature for the specified polynomial reactions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}

lemma example_admissible (hl : 0 < L) (hh : 1 ≤ n) : admissible (exampleModel L n) := by
  refine ⟨hl,hh,1,one_pos,Eventually.of_forall fun v => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact contDiffAt_const
  · change ContDiffAt ℝ ∞ (fun z : State => z.1 * z.2.1^2) v
    fun_prop
  · intro he
    change |(0:ℝ)| ≤ 1 * _
    rw [abs_zero]
    positivity

lemma quadratic_derivative (hp : p.H = 0) (z : State) :
    fderiv ℝ p.f z = (2*z.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
  have he : p.f = fun v : State => v.1^2 - v.2.1 := by
    ext v
    simp [Model.f,hp]
  rw [he]
  exact ((((hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).pow 2).sub
    ((hasFDerivAt_fst (𝕜:=ℝ) (p:=z.2)).comp z
      (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)))).congr_fderiv (by simp)).fderiv

lemma quadratic_slopes (hp : p.H = 0) :
    dx p.f = (fun z => 2*z.1) ∧ dy p.f = (fun _ => -1) := by
  constructor <;> ext z <;> simp [dx,dy,partialR,quadratic_derivative hp]

lemma quadratic_curvature (hp : p.H = 0) (j : ℕ) : curvature p j = (μ p j)⁻¹ ^ 2 := by
  have h := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:State))).const_mul (2:ℝ)).fderiv
  rw [curvature,(quadratic_slopes hp).1,(quadratic_slopes hp).2]
  simp [dy,partialR,h]

lemma quadratic_weight (hl : 0 < p.L) (hp : p.H = 0) (ip : IncomingParams p)
    (B : Box) (m : Family) (hj : 0 < j) : 0 < weightAt ip B m j := by
  rw [weightAt,quadratic_curvature hp]
  exact mul_pos (pow_pos (inv_pos.mpr (mu_pos hl hj)) _) (pow_pos (gain_pos _ _ _ _) _)

end FoldExit.Sampling
