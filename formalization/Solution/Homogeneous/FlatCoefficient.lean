module

public import Solution.Homogeneous.FlatInverse

@[expose] public section

/-! # The homogeneous reduced variational coefficient in each cosine coordinate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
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

def slowFactor (p : Model) (a b : ℝ) (j : ℕ) :=
  if j = 0 then 0 else dx p.g (a,b,0)*lowerFactor p a b j+dy p.g (a,b,0)

lemma slow_factor (hr : AtRoot ip 0 (flat b)) (hc : chartOK p 0 (graph ip) B)
    (hu : lowerU ip.rp.fc 0 (flat b) = flat a) (y : X) (j : ℕ) :
    slowD ip 0 (flat b) y j = slowFactor p a b j * y j := by
  have hs := hr.safe
  rw [hu] at hs
  have he := hr.chain hc y
  dsimp only at he
  rw [hu,flat_gu ip.rp.fc.fb.hL hs,flat_gv ip.rp.fc.fb.hL hs] at he
  rw [he,lp.coeFn_add,Pi.add_apply,Q_apply,Q_apply,slowFactor]
  split
  · simp
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_factor hr hu]
  ring

def diagonal (G : ℝ → X →L[ℝ] X) (j : ℕ) (t : ℝ) := G t (axis j) j

lemma central_diagonal (W : Domain ip B m) (ht : t ∈ Ico 0 (central B m).T) (y : X) (j : ℕ) :
    let L := coefficient ip (central B m)
    L t y j = diagonal L j t * y j := by
  intro L
  have hw := flat_member W
  have hs := Ico_subset_Icc_self ht
  have hr : AtRoot ip 0 ((central B m).path t) :=
    ⟨hw.window.field _ hs,hw.red.2.2.2.2.1 _ ht⟩
  have hu := central_lower W hs
  rw [central_path W hs] at hr hu
  change slowD ip 0 ((central B m).path t) y j =
    slowD ip 0 ((central B m).path t) (axis j) j * y j
  rw [central_path W hs,slow_factor hr W.chart hu,slow_factor hr W.chart hu,axis_apply,
    ite_eq_left rfl,mul_one]

end FoldExit.Homogeneous
