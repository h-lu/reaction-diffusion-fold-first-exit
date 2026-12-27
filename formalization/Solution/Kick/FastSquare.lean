module

public import Solution.Kick.TrialLimits

@[expose] public section

/-! # Uniform bound for the quadratic fast source of a slow perturbation -/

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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w}

def squareCost (h : Setup ip B m E b θ I) (K : ℝ) :=
  Dual.cost p 0 * (residualCost K (dissipation p B.b) h.L)^2

lemma height_sq_le (hl : 0 < p.L) (hn : 0 < n) (H : ℕ) (α : ℝ) :
    (height p H n α / Real.sqrt (q p n)) ^ 2 ≤ Separation.mass p H n α := by
  rw [div_pow,Real.sq_sqrt (q_pos p n).le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mu_pos hl hn)
    (show μ p n ≤ q p n from le_add_of_nonneg_left zero_le_one)

lemma fast_square (P : Perturbation h x y ε T false H n j α) (hK : Gain K)
    (ht : t ∈ Icc 0 T) (hk : 2 ≤ k) :
    ‖lower p k (fastError p m x y ε t)‖ ≤ squareCost h K * Separation.mass p H n α := by
  have hl := ip.rp.fc.fb.hL
  have hz : initialU p x y = 0 := by rw [P.input,(pair_initial h.hh).1]; rfl
  have hd : restU p m x y ε t = Injection.du m x y ε t := by
    rw [restU,Injection.residual,hz,← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht.1),
      map_zero,sub_zero]
  have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans (P.energy_error hK ht)
  unfold Convolution.component at hu
  rw [hd] at hu
  have hc := (Dual.cost_pos p 0).le
  have hn : 0 < n := by have := P.large.two; omega
  apply (Correction.lower_antitone p hk _).trans
  apply (product_two hl _ _).trans
  rw [mul_assoc,← sq,squareCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (height_sq_le hl hn _ _) (sq_nonneg _)

lemma uniform_fast (hp : quadraticModel p) (P : Perturbation h x y ε T false H n j α)
    (hm : uniformMatrix h x k L) (hk : 2 ≤ k) (hn : Cut p L N₀) (hK : Gain K)
    (hs : σ = Separation.mass p H n α)
    (hv : ∀ t ∈ Icc 0 T, ‖lower p k (Injection.dv m x y ε t)‖ ≤ A*σ)
    (ht : t ∈ Icc 0 T) :
    ‖lower p k (Injection.du m x y ε t)‖ ≤
      (Deep.gain p N₀ k (dissipation p B.b) * (A + squareCost h K)) * σ := by
  subst σ
  let C := (A + squareCost h K) * Separation.mass p H n α
  have hl := ip.rp.fc.fb.hL
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖lower p k (Injection.dv m x y ε t)‖ + ‖lower p k (fastError p m x y ε t)‖ ≤ C := by
    unfold C
    rw [add_mul]
    exact add_le_add (hv t ht) (fast_square P hK ht hk)
  have hc := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb t ht)
  have hd : Driven p k (dissipation p B.b) L T 0 (Injection.du m x y ε)
      (df p m x y ε) (fun _ => C) := by
    refine ⟨hl,h.W.slope,zero_le_one.trans hm.1,P.time,slow_wave_fast P,P.free.2.2,
      ⟨continuousOn_const,fun _ _ => hc⟩,?_⟩
    intro s hst
    refine ⟨_,(hm.2 P.toMotion s hst).shift,?_⟩
    rw [expand_fast hp P.toMotion hst,add_sub_right_comm,add_sub_right_comm,shift_identity hl,map_add]
    apply (norm_add_le _ _).trans
    rw [map_neg,norm_neg]
    exact hb s hst
  have hf := hd.maximum hn (fun _ _ => le_refl C) ht
  rwa [map_zero,norm_zero,mul_zero,zero_add,← mul_assoc] at hf

end FoldExit.Kick
