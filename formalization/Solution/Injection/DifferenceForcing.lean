module

public import Solution.Injection.PairMotion

public section

/-! # Drift estimates for full PDE differences before subtracting the heat flow -/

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

lemma no_omitted (hl : 0 < p.L) (φ : Reaction) (ε t : ℝ) (r₁ r₂ : Run) :
    omitted p 0 φ ε r₁ r₂ t = 0 := by
  simp only [omitted,row,high,proj_zero,sub_self,← Dual.mul_eq hl,← mulXCLM_apply p hl,
    map_zero,add_zero]

lemma Motion.fast_shifted (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (ht : t ∈ Icc 0 T) :
    ‖lower p k (df p m x y ε t - (-dissipation p B.b) • du m x y ε t)‖ ≤
      dissipation p B.b/2 * component p k (du m x y ε) t +
        h.L * component p k (dv m x y ε) t := by
  have hl := ip.rp.fc.fb.hL
  unfold df
  rw [drift_u_eq,proj_zero,row_decomposition hl h.W.region.fast (H.pair ht).data 0,
    no_omitted hl,add_zero]
  exact linear_fast hl hk (H.matrix ht) 0

lemma Motion.slow (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (ht : t ∈ Icc 0 T) :
    ‖lower p k (dg p m x y ε t)‖ ≤ h.L *
      (component p k (du m x y ε) t + component p k (dv m x y ε) t) := by
  have hl := ip.rp.fc.fb.hL
  unfold dg
  rw [projected_slow hl h.W.region.slow (H.pair ht).data,no_omitted hl,add_zero,
    proj_zero,lower_Q]
  exact (norm_Q_le _).trans ((linear_slow hl hk (H.matrix ht) 0).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (I.range ⟨H.param.1,H.unit⟩).2) le_rfl) h.W.bound.pos.le))

lemma component_split (p : Model) (k : ℕ) (D : ℝ) (w : X) (U : ℝ → X) (t : ℝ) :
    component p k U t ≤ component p k (residual p D w U) t + ‖lower p k (heat p (D*t) w)‖ := by
  simp only [Convolution.component,residual,map_sub]
  exact sub_le_iff_le_add.mp (norm_sub_norm_le _ _)

end FoldExit.Injection
