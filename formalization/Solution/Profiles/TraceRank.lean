module

public import Solution.Profiles.LocalPerturbation

@[expose] public section

/-! # Persistence of the two-dimensional evaluation rank away from the left boundary -/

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


def determinant (T : Plane → Plane) :=
  (T (1,0)).1 * (T (0,1)).2 - (T (0,1)).1 * (T (1,0)).2

lemma full_rank (T : Plane →L[ℝ] Plane) (hd : determinant T ≠ 0) :
    T.range = ⊤ := by
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    have h₀ := map_add T (y.1 • ((1,0):Plane)) (y.2 • ((0,1):Plane))
    rw [show y.1 • ((1,0):Plane) + y.2 • ((0,1):Plane) = y by ext <;> simp,
      hy,map_smul,map_smul] at h₀
    have h₁ := congrArg Prod.fst h₀
    have h₂ := congrArg Prod.snd h₀
    simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at h₁ h₂
    apply Prod.ext
    · apply mul_left_cancel₀ hd
      unfold determinant
      rw [Prod.fst_zero,mul_zero]
      linear_combination -(T (0,1)).2 * h₁ + (T (0,1)).1 * h₂
    · apply mul_left_cancel₀ hd
      unfold determinant
      rw [Prod.snd_zero,mul_zero]
      linear_combination (T (1,0)).2 * h₁ - (T (1,0)).1 * h₂
  exact LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp hi)

variable (F : Boundary.Frame ip B m a c)


def rows (t : ℝ) (v : X) (y : Plane) : Plane :=
  (value p (fderiv ℝ (m.graph 0).lower v (low F y)) t,value p (low F y) t)

lemma rank_near_edge :
    ∀ᶠ t in 𝓝 (edge p), determinant (rows F t (flat B.b)) ≠ 0 := by
  have he (y : Plane) : rows F (edge p) (flat B.b) y = y :=
    Prod.ext (F.values (slice y)).1 (F.values (slice y)).2.1
  have hd : determinant (rows F (edge p) (flat B.b)) ≠ 0 := by simp [determinant,he]
  have hc : Continuous (fun t => determinant (rows F t (flat B.b))) := by
    simp only [determinant,rows]
    exact ((continuous_value ip.rp.fc.fb.hL _).mul (continuous_value ip.rp.fc.fb.hL _)).sub
      ((continuous_value ip.rp.fc.fb.hL _).mul (continuous_value ip.rp.fc.fb.hL _))
  exact (hc.tendsto _).eventually (eventually_ne_nhds hd)

end FoldExit.Profiles
