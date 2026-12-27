module

public import Solution.Profiles.SlowValue

@[expose] public section

/-! # Differential of the scalar slow state at the center -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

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

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}

variable (R : SlowValue p B)

def SlowValue.law (z : State) := R.shift (z.1,z.2.1)

lemma SlowValue.smooth : ∀ᶠ z in 𝓝 (0:State), ContDiffAt ℝ ∞ R.law z := by
  have ht : Tendsto (fun z : State => (z.1,z.2.1)) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.fst.continuousAt.tendsto)
  filter_upwards [ht.eventually R.regular] with z hz
  exact hz.comp z (f:=fun z : State => (z.1,z.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma SlowValue.law_zero : R.law 0 = 0 := R.zero

lemma SlowValue.formula (hr : Entry.RegularPoint p B.b) (a b : ℝ) :
    dx p.f (state p B) * a + dy p.f (state p B) * (dx R.law 0 * a + dy R.law 0 * b) = b := by
  let y : ℝ → State := fun t => (t*a,t*b,0)
  have he : y 0 = 0 := by simp [y]
  have hd : HasDerivAt y ((a,b,0):State) 0 := by
    simpa only [one_mul,y] using (((hasDerivAt_id' (0:ℝ)).mul_const a).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const b).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))))
  have hl := (R.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [← he] at hl
  have hl' := hl.comp_hasDerivAt (f:=y) (l:=R.law) 0 hd
  rw [he] at hl'
  have hh := ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (center p B.b)
  have ht := hh.prodMk ((hl'.const_add B.b).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  let z : ℝ → State := fun t => (center p B.b+t*a,B.b+R.law (y t),0)
  have hz : z 0 = state p B := by simp [z,he,R.law_zero,state]
  have hf : ContDiffAt ℝ ∞ p.f (state p B) := contDiffAt_f_reaction hr.smooth.self_of_nhds.1
  have hfd := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [← hz] at hfd
  have hu := hfd.comp_hasDerivAt (f:=z) (l:=p.f) 0 ht
  rw [hz,one_mul] at hu
  have H : Tendsto (fun t : ℝ => (t*a,t*b)) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun t : ℝ => (t*a,t*b)) by fun_prop).tendsto 0
  have h₁ : HasDerivAt (fun t => t*b) _ 0 := hu.congr_of_eventuallyEq
    ((H.eventually R.equation).mono fun t ht => ht.symm)
  have h₂ := h₁.unique ((hasDerivAt_id' (0:ℝ)).mul_const b)
  have decomp (u v : ℝ) : ((u,v,0):State) = u • ((1,0,0):State) + v • ((0,1,0):State) := by
    ext <;> simp
  rw [one_mul,decomp a b,map_add,map_smul,map_smul,decomp a _,map_add,map_smul,map_smul] at h₂
  simp only [dx,dy,partialR,smul_eq_mul] at *
  linear_combination h₂

end FoldExit.Profiles
