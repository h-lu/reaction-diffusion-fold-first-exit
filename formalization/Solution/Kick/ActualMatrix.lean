module

public import Solution.Kick.BaseSlope

@[expose] public section

/-! # Uniform linearization estimates on a fixed smooth background -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}

structure Matrix (p : Model) (k : ℕ) (γ L : ℝ) (u v : X) : Prop where
  one : 1 ≤ L
  shift : admissibleFactor p k γ L ((2:ℝ) • u - flat (-γ))
  slow₁ : controls p k (mulX p v v) L
  slow₂ : controls p k ((2:ℝ) • mulX p u v) L

lemma Matrix.slow_bound (M : Matrix p k γ L u v) (hl : 0 < p.L) (ξ η : X) :
    ‖lower p k (slowLinear p u v ξ η)‖ ≤ L * (‖lower p k ξ‖ + ‖lower p k η‖) := by
  have hk : k ≤ k+2 := by omega
  rw [slowLinear,lower_Q,mul_add]
  refine (norm_Q_le _).trans ?_
  rw [map_add,Dual.mul_eq hl _ ξ,Dual.mul_eq hl _ η]
  exact (norm_add_le _ _).trans (add_le_add (M.slow₁.apply hl hk ξ) (M.slow₂.apply hl hk η))

def matrixSize (p : Model) (k : ℕ) (γ C : ℝ) :=
  max 1 (max (cost p k * (|(2:ℝ)| * C+|-γ|))
    (max (cost p k * (2*prodCost p k*C*C)) (cost p k * (|(2:ℝ)| * (2*prodCost p k*C*C)))))

lemma matrix_sob (hl : 0 < p.L) (hu : Sob p k u C) (hv : Sob p k v C)
    (hs : controls p 0 ((2:ℝ) • u - flat (-γ)) (γ/2)) :
    Matrix p k γ (matrixSize p k γ C) u v := by
  refine ⟨le_max_left _ _,⟨hs,?_⟩,?_,?_⟩
  · exact (controls.of_sob (sob_sub (sob_smul hu _) (sob_flat p k _))).mono
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [Dual.mul_eq hl]
    exact (controls.of_sob (sob_product hl hv hv)).mono
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  rw [Dual.mul_eq hl]
  exact (controls.of_sob (sob_smul (sob_product hl hu hv) _)).mono
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

def uniformMatrix (h : Setup ip B m E b θ I) (x : Input) (k : ℕ) (L : ℝ) :=
  1 ≤ L ∧ ∀ {y ε T}, Motion h x y ε T → ∀ t ∈ Icc 0 T,
    Matrix p k (dissipation p B.b) L ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)

theorem matrix_exists (hp : quadraticModel p) (h : Setup ip B m E b θ I)
    (hx : x ∈ ball p B) (hs : regularData p x) (k : ℕ) :
    ∃ L, uniformMatrix h x k L := by
  obtain ⟨C,_,hC⟩ := smooth_trajectories h hx hs k
  refine ⟨matrixSize p k (dissipation p B.b) C,le_max_left _ _,?_⟩
  intro y ε T P t ht
  have hf := (hC 0 ε P.param t ⟨ht.1,ht.2.trans P.live.1⟩).fields
  exact matrix_sob ip.rp.fc.fb.hL hf.fast hf.slow (small_slope hp P ht)

end FoldExit.Kick
