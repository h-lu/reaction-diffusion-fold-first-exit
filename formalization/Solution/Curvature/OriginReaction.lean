module

public import Solution.Curvature.OriginPartials

@[expose] public section

/-! # Differentiating a substitution operator along two field curves through zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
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

lemma react_zero (hl : 0 < p.L) (φ : Reaction) : react p φ 0 0 0 = flat (φ 0) := by
  apply Memory.pack hl
  intro x _
  simp only [value_zero,Spectral.value_flat]
  rfl

def reactionSlope (φ : Reaction) (u v : X) := dx φ 0 • u+dy φ 0 • v

lemma reaction_slope (hl : 0 < p.L) (hφ : ContDiffAt ℝ ∞ φ 0) (u v : X) :
    fderiv ℝ (fun q : ℝ × X × X => react p φ q.1 q.2.1 q.2.2) (0,0,0) (0,u,v) =
      reactionSlope φ u v := by
  have hs : ∀ x ∈ domK p, ContDiffAt ℝ ∞ φ (value p 0 x,value p 0 x,0) := by
    simp only [value_zero]; exact fun _ _ => hφ
  ext j
  unfold react
  rw [fderiv_pointwise_coord hl hs,← analysis_value_eq hl (reactionSlope φ u v)]
  congr 2
  funext x
  rw [value_zero,reactionSlope,value_add hl,value_smul,value_smul]
  have he : (value p u x,value p v x,(0:ℝ)) =
      value p u x • ((1,0,0):State)+value p v x • ((0,1,0):State) := by simp
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (value p u x),
    mul_comm (value p v x)]
  rfl

lemma react_curve (hl : 0 < p.L) (hφ : ContDiffAt ℝ ∞ φ 0)
    (h₀ : U 0 = 0) (h₁ : V 0 = 0) (hu : HasDerivAt U u 0) (hv : HasDerivAt V v 0) :
    HasDerivAt (fun t => react p φ 0 (U t) (V t)) (reactionSlope φ u v) 0 := by
  have hs : ∀ x ∈ domK p, ContDiffAt ℝ ∞ φ (value p (U 0) x,value p (V 0) x,0) := by
    simp only [h₀,h₁,value_zero]; exact fun _ _ => hφ
  have hd := ((contDiffAt_pointwise hl hs).differentiableAt (by simp)).hasFDerivAt
  have he := hd.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hu.prodMk hv))
  simp only [h₀,h₁] at he
  rw [← reaction_slope hl hφ]
  exact he

lemma force_curve (ha : admissible p) (h₀ : U 0 = 0) (h₁ : V 0 = 0)
    (hu : HasDerivAt U u 0) (hv : HasDerivAt V v 0) :
    HasDerivAt (fun t => F p 0 0 (U t) (V t)) (-v) 0 := by
  have he := react_curve ha.1 (smooth_fast ha) h₀ h₁ hu hv
  have hd : dx p.f 0 = 0 := d1_f_zero ha
  have hs : dy p.f 0 = -1 := d2_f_eq_neg_one ha
  rw [reactionSlope,hd,hs,zero_smul,neg_one_smul,zero_add] at he
  simp only [F,proj_zero]
  exact he

end FoldExit.Curvature
