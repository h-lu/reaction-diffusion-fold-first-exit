module

public import Solution.Profiles.StrictSubstitution

public section

/-! # An implicit scalar correction with zero first derivative -/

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

lemma zero_correction {G : Plane → ℝ} {T : Plane →L[ℝ] ℝ}
    (h₀ : G 0 = 0) (hd : HasStrictFDerivAt G T 0)
    (hx : T (1,0) = 0) (hy : T (0,1) ≠ 0) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ HasDerivAt f 0 0 ∧ ∀ᶠ s in 𝓝 0, G (s,f s) = 0 := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod T
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have h₁ : x.1 = 0 := congrArg Prod.fst hx
    have h₂ : T x = 0 := congrArg Prod.snd hx
    have he : x = x.2 • ((0,1) : Plane) := by ext <;> simp [h₁]
    rw [he,map_smul,smul_eq_mul] at h₂
    exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right hy)
  have hj : Function.Surjective L := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hj⟩).toContinuousLinearEquiv
  have hh : HasStrictFDerivAt (triangular G) (e : Plane →L[ℝ] Plane) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk hd
  let g := hh.localInverse (triangular G) e 0
  have he : triangular G 0 = 0 := Prod.ext rfl h₀
  have h₁ : g 0 = 0 := by
    have h := hh.localInverse_apply_image
    rw [he] at h
    exact h
  have ht : HasFDerivAt g (e.symm : Plane →L[ℝ] Plane) 0 := by
    have h := hh.to_localInverse.hasFDerivAt
    rw [he] at h
    exact h
  have hc : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) ((1,0):Plane) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ := ht.comp_hasDerivAt (f:=fun s => (s,(0:ℝ))) (l:=g) 0 hc
  have h₃ : e.symm (1,0) = (1,0) := e.symm_apply_eq.mpr (Prod.ext rfl hx.symm)
  change HasDerivAt _ (e.symm (1,0)) _ at h₂
  rw [h₃] at h₂
  refine ⟨fun s => (g (s,0)).2,congrArg Prod.snd h₁,h₂.snd,?_⟩
  have hw : ∀ᶠ x in 𝓝 0, triangular G (g x) = x := by
    have h := hh.eventually_right_inverse
    rwa [he] at h
  filter_upwards [hc.continuousAt.eventually hw] with s hs
  change ((g (s,0)).1,G (g (s,0))) = (s,0) at hs
  conv_lhs => arg 1; arg 1; rw [← (Prod.mk.inj hs).1]
  exact (Prod.mk.inj hs).2

end FoldExit.Profiles
