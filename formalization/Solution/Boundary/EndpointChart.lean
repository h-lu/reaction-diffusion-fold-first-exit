module

public import Solution.Boundary.ThreeParameters

@[expose] public section

/-! # Exact prescription of the two endpoint values by local inversion -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

variable (F : Frame ip B m a c)

def Frame.chart (y : Params) : Params :=
  let e := atLeft ip.rp.fc.fb.hL
  let v := flat B.b + F.slow y
  ((e ((m.graph 0).lower v) - center p B.b,e v - B.b),y.2)

lemma Frame.origin (J : Upper.Context h) : F.chart 0 = 0 := by
  simp [chart,(Memory.lower_at_flat J.box.layer).2,atLeft_apply,Spectral.value_flat]

lemma Frame.differential (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) :
    HasStrictFDerivAt F.chart (ContinuousLinearEquiv.refl ℝ Params).toContinuousLinearMap 0 := by
  let e := atLeft ip.rp.fc.fb.hL
  let U := (m.graph 0).lower
  let V := fun y : Params => flat B.b + F.slow y
  let d := fderiv ℝ U (flat B.b)
  have hh := root_regular h W
  have hu : HasStrictFDerivAt U d (V 0) := by
    have he : V 0 = flat B.b := by simp [V]
    rw [he]
    exact hh.hasStrictFDerivAt ((hh.differentiableAt (by norm_num)).hasFDerivAt) (by norm_num)
  have hv : HasStrictFDerivAt V F.slow 0 := F.slow.hasStrictFDerivAt.const_add _
  have hx := (e.hasStrictFDerivAt.comp 0 (hu.comp 0 hv)).sub_const (center p B.b)
  have hy := (e.hasStrictFDerivAt.comp 0 hv).sub_const B.b
  let π := ContinuousLinearMap.snd ℝ Plane ℝ
  have ht := (hx.prodMk hy).prodMk π.hasStrictFDerivAt
  have he : ((e.comp (d.comp F.slow)).prod (e.comp F.slow)).prod π =
      (ContinuousLinearEquiv.refl ℝ Params).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact Prod.ext (Prod.ext (F.values y).1 (F.values y).2.1) rfl
  rw [← he]
  exact ht

lemma Frame.invert (J : Upper.Context h) (W : Sensitivity.Domain ip B m) :
    ∃ f : Params → Params, f 0 = 0 ∧ HasFDerivAt f (ContinuousLinearMap.id ℝ Params) 0 ∧
      ∀ᶠ y in 𝓝 0, F.chart (f y) = y := by
  have hd := F.differential h W
  have he := hd.localInverse_apply_image
  have ht := hd.to_localInverse.hasFDerivAt
  have hh := hd.eventually_right_inverse
  rw [F.origin J] at he ht hh
  exact ⟨_,he,ht,hh⟩

def target (p : Model) (B : Box) (y : Plane) : State :=
  (center p B.b + y.1,B.b + y.2,0)

lemma Frame.hits (hh : 1 ≤ p.h) {y z : Params} (he : F.chart y = z) :
    pair ip.rp.fc.fb.hL ((m.graph 0).lower (FoldExit.down p (F.entry y))) (FoldExit.down p (F.entry y)) =
      target p B z.1 := by
  subst z
  rw [F.down hh]
  simp only [pair,target,chart,add_sub_cancel]

end FoldExit.Boundary
