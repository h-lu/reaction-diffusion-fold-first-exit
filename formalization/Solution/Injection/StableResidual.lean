module

public import Solution.Injection.DifferenceForcing

@[expose] public section

/-! # Transfer of the free heat envelope to the forced system -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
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

def boundsHeat (p : Model) (x y : Input) (k : ℕ) (ε T : ℝ) (Z : ℝ → ℝ) :=
  Majorant T Z ∧ ∀ t ∈ Icc 0 T, ‖lower p k (heat p (1*t) (initialU p x y))‖ +
    ‖lower p k (heat p (ε*t) (initialV p x y))‖ ≤ Z t

def forcingCost (γ L : ℝ) := 2*γ+L

lemma forcingCost_pos (hγ : 0 < γ) (hL : 0 ≤ L) : 0 < forcingCost γ L := by
  unfold forcingCost; positivity

lemma shift_residual (hγ : 0 < γ) (p : Model) (k : ℕ) (w u v : X) :
    ‖lower p k (v - (-γ) • (u-w))‖ ≤
      ‖lower p k (v - (-γ) • u)‖ + γ*‖lower p k w‖ := by
  rw [smul_sub,sub_sub_eq_add_sub,show v + (-γ) • w - (-γ) • u =
    (v-(-γ) • u) + (-γ) • w by abel,map_add]
  apply (norm_add_le _ _).trans
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hγ]

lemma Motion.forced (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (hz : boundsHeat p x y k ε T Z) :
    Forced p k ε T (dissipation p B.b) h.L (restU p m x y ε) (restV p m x y ε)
      (df p m x y ε) (dg p m x y ε)
      (fun t => forcingCost (dissipation p B.b) h.L * Z t) (fun t => h.L * Z t) := by
  have hγ := h.W.slope
  have hl := h.W.bound.pos.le
  have hu := component_split p k 1 (initialU p x y) (du m x y ε)
  have hv := component_split p k ε (initialV p x y) (dv m x y ε)
  obtain ⟨hf,hg,hc⟩ := H.free
  refine ⟨H.time,H.param.1,hγ,hl,hf,hg,hc,hz.1.left (forcingCost_pos hγ hl).le,
    hz.1.left hl,?_,?_⟩
  · intro t ht
    refine (shift_residual hγ p k _ _ _).trans ((add_le_add (H.fast_shifted hk ht) le_rfl).trans ?_)
    have hb := hz.2 t ht
    have h₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans hb
    have h₂ := (le_add_of_nonneg_left (norm_nonneg _)).trans hb
    unfold forcingCost restU restV
    linarith only [mul_le_mul_of_nonneg_left (hu t) hγ.le,mul_le_mul_of_nonneg_left (hv t) hl,
      mul_le_mul_of_nonneg_left h₁ hγ.le,mul_le_mul_of_nonneg_left h₂ hl,mul_nonneg hγ.le (hz.1.nn t ht)]
  intro t ht
  refine (H.slow hk ht).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hl
  unfold restU restV
  linarith only [hu t,hv t,hz.2 t ht]

end FoldExit.Injection
