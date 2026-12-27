module

public import Solution.Kick.TrialPath

public section

/-! # Exact equations for the normalized difference from a trial path -/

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

lemma fast_linear (hl : 0 < p.L) (u ξ η ξ' η' : X) (c : ℝ) :
    fastLinear p u (c • ξ-ξ') (c • η-η') = c • fastLinear p u ξ η - fastLinear p u ξ' η' := by
  simp only [fastLinear,← mulXCLM_apply p hl,map_sub,map_smul,smul_sub]
  abel

lemma slow_linear (hl : 0 < p.L) (u v ξ η ξ' η' : X) (c : ℝ) :
    slowLinear p u v (c • ξ-ξ') (c • η-η') =
      c • slowLinear p u v ξ η - slowLinear p u v ξ' η' := by
  simp only [slowLinear,← QCLM_eq_Q,← mulXCLM_apply p hl,map_add,map_sub,map_smul,smul_add]
  abel

lemma Trial.equationF (D : Trial p ε T w) (hp : quadraticModel p) (P : Motion h x y ε T)
    (ht : t ∈ Icc 0 T) (σ : ℝ) :
    D.errF m x y σ t = fastLinear p ((m.run 0 ε x).u t) (D.errU m x y σ t) (D.errV m x y σ t) +
      (σ⁻¹ • fastError p m x y ε t + D.defectF (m.run 0 ε x) t) := by
  rw [errF,expand_fast hp P ht,errU,errV,fast_linear ip.rp.fc.fb.hL,fastError,defectF,smul_add]
  abel

lemma Trial.equationG (D : Trial p ε T w) (hp : quadraticModel p) (P : Motion h x y ε T)
    (ht : t ∈ Icc 0 T) (σ : ℝ) :
    D.errG m x y σ t = slowLinear p ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)
      (D.errU m x y σ t) (D.errV m x y σ t) +
      (σ⁻¹ • slowError p m x y ε t + D.defectG (m.run 0 ε x) t) := by
  rw [errG,expand_slow hp P ht (freeV p x y ε t),errU,errV,slow_linear ip.rp.fc.fb.hL,
    slowError,defectG,mainSource,smul_sub,smul_add,smul_add]
  abel

lemma slow_wave_fast (P : Perturbation h x y ε T false H n j α) :
    mild p 0 1 0 (Icc 0 T) 0 (df p m x y ε) (Injection.du m x y ε) := by
  have he : initialU p x y = 0 := by rw [P.input,(pair_initial h.hh).1]; rfl
  have hh : ∀ t ∈ Icc 0 T, restU p m x y ε t = Injection.du m x y ε t := by
    intro t ht
    rw [restU,Injection.residual,he,← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht.1),
      map_zero,sub_zero]
  have hf := P.free.1
  refine ⟨(hh _ (left_mem_Icc.mpr P.time)).symm.trans hf.1,hf.2.1.congr
    (fun t ht => (hh t ht).symm),?_⟩
  intro t ht
  rw [← hh t ht]
  exact hf.2.2 t ht

end FoldExit.Kick
