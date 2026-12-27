module

public import Solution.Profiles.TwoFrequencies

@[expose] public section

/-! # Smooth local inversion in the second scalar variable -/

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

variable {G : Plane → ℝ} {y₀ : Plane}

def triangular (G : Plane → ℝ) (y : Plane) := (y.1,G y)

lemma invertible (hG : ContDiffAt ℝ ∞ G y₀) (hy : dv G y₀ ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (triangular G) L.toContinuousLinearMap y₀ := by
  let D := fderiv ℝ G y₀
  let T := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hh := hG.differentiableAt (by simp)
  have hd : HasFDerivAt (triangular G) T y₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hh.hasFDerivAt
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have h₁ : x.1 = 0 := congrArg Prod.fst hx
    have h₂ : D x = 0 := congrArg Prod.snd hx
    have he : x = x.2 • ((0,1) : Plane) := by ext <;> simp [h₁]
    rw [he,map_smul,smul_eq_mul] at h₂
    rw [Entry.dv_eq hh] at hy
    exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right hy)
  have hj : Function.Surjective T := (LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,hj⟩).toContinuousLinearEquiv,hd⟩

lemma solve_second (h₀ : G 0 = 0) (hc : ∀ᶠ y in 𝓝 (0:Plane), ContDiffAt ℝ ∞ G y)
    (hd : dv G 0 ≠ 0) :
    ∃ H : Plane → ℝ, H 0 = 0 ∧ ∀ᶠ y in 𝓝 (0:Plane),
      ContDiffAt ℝ ∞ H y ∧ G (y.1,H y) = y.2 := by
  have hf := hc.self_of_nhds
  obtain ⟨L,hL⟩ := invertible hf hd
  have ht : ContDiffAt ℝ ∞ (triangular G) 0 := contDiffAt_fst.prodMk hf
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := ht.toOpenPartialHomeomorph (triangular G) hL hn
  have he : e 0 = 0 := Prod.ext rfl h₀
  have hmem : (0:Plane) ∈ e.target := he ▸ ht.image_mem_toOpenPartialHomeomorph_target hL hn
  have hinv : e.symm 0 = 0 := by
    have hh : e.symm (e 0) = 0 := e.left_inv (ht.mem_toOpenPartialHomeomorph_source hL hn)
    rwa [he] at hh
  have hi := (e.continuousAt_symm hmem).tendsto
  rw [hinv] at hi
  have hv := (Entry.dv_smooth hf).continuousAt.eventually (eventually_ne_nhds hd)
  refine ⟨fun y => (e.symm y).2,congrArg Prod.snd hinv,?_⟩
  filter_upwards [e.open_target.mem_nhds hmem,hi.eventually hc,hi.eventually hv] with y hy hc' hv'
  obtain ⟨R,hR⟩ := invertible hc' hv'
  have hr : ContDiffAt ℝ ∞ (triangular G) (e.symm y) := contDiffAt_fst.prodMk hc'
  have hy' : ( (e.symm y).1,G (e.symm y)) = y := e.right_inv hy
  refine ⟨(e.contDiffAt_symm hy hR hr).snd,?_⟩
  have he₁ : (e.symm y).1 = y.1 := (Prod.mk.inj hy').1
  rw [← he₁]
  exact (Prod.mk.inj hy').2

end FoldExit.Profiles
