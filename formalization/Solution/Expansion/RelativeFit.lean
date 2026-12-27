module

public import Solution.Expansion.PacketFit

@[expose] public section

/-! # A relative error coefficient for the two single-packet regimes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}

def factor (ip : IncomingParams p) (K L : ℝ) (n : ℕ) (α : ℝ) :=
  4 * (cost p 0 * K) *
    (modulus p (ip.R_inc+ip.R_inc) (totalSize p L n α) * (L/Real.sqrt (q p n)+2) +
      2*(L/Real.sqrt (q p n)))

lemma factor_nn (ip : IncomingParams p) (hK : 0 < K) (hL : 0 < L) (n : ℕ) (α : ℝ) :
    0 ≤ factor ip K L n α := by
  have hp := cost_pos p 0
  have hm := modulus_nn ip.rp.fc.fb.hL (ip.R_inc+ip.R_inc) (totalSize p L n α)
  unfold factor
  positivity

lemma factor_bound (ip : IncomingParams p) (hK : 0 < K)
    (hM : 0 ≤ M) (hm : M ≤ totalSize p L n α) :
    4 * price p K (modulus p (ip.R_inc+ip.R_inc) (totalSize p L n α)) (remainderSize p L n α) M ≤
      (factor ip K L n α * height p p.h n α) * M := by
  let a := modulus p (ip.R_inc+ip.R_inc) (totalSize p L n α)
  have hc := cost_pos p 0
  have ha : 0 ≤ a := modulus_nn ip.rp.fc.fb.hL _ _
  apply le_trans (b:=4 * (cost p 0 * K * (a * totalSize p L n α + 2*remainderSize p L n α) * M))
  · unfold price
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm ha) le_rfl)
        (mul_pos hc hK).le) hM) (by norm_num)
  apply le_of_eq
  unfold factor a totalSize remainderSize
  ring

lemma fit_point (P : Perturbation h x y ε T fast p.h n j α) (hK : Gain K)
    (hf : HessianControl φ h.R L) (hd : fast = true ∨ d = 0) (ht : t ∈ Icc 0 T) :
    let R := residualCost K (dissipation p B.b) h.L
    errorSize ip.rp.fc.fb.hL φ m x y fast d n j α ε t ≤
      (factor ip L R n α * height p p.h n α) * energyEnvelope p m x y ε fast p.h n α t := by
  obtain ⟨hm,hb⟩ := packet_fit P hK ht
  have hh := (P.pair ht).data
  have hl := ip.rp.fc.fb.hL
  have ht' := model_error hl hf hh.start hh.finish hb
    (single hl hd (m.run 0 ε x) φ n j α ε t)
  exact ht'.trans (factor_bound ip hf.pos ((norm_nonneg _).trans hb.sizeU) hm)

lemma q_top (hl : 0 < p.L) : Tendsto (q p) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)

lemma height_zero (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : Tendsto N atTop atTop) (α : ℝ) :
    Tendsto (fun i => height p p.h (N i) α) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop (by omega : p.h ≠ 0)).comp
    ((q_top hl).comp hn))).const_div_atTop α

lemma factor_zero (ip : IncomingParams p) (hh : 1 ≤ p.h) (hn : Tendsto N atTop atTop)
    (K L α : ℝ) : Tendsto (fun i => factor ip K L (N i) α) atTop (𝓝 0) := by
  have hl := ip.rp.fc.fb.hL
  have ht := Real.tendsto_sqrt_atTop.comp ((q_top hl).comp hn)
  have h₁ := height_zero hl hh hn α
  have h₂ := ((h₁.div_atTop ht).const_mul L).add (h₁.const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h₂
  have h₃ := modulus_zero hl (ip.R_inc+ip.R_inc) h₂
  have h₄ := ht.const_div_atTop L
  simpa only [factor,totalSize,remainderSize,Function.comp_def,zero_mul,add_zero,mul_zero] using
    ((h₃.mul (h₄.add_const 2)).add (h₄.const_mul 2)).const_mul (4*(cost p 0*K))

end FoldExit.Expansion
