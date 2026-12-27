module

public import Solution.Carrier.OffsetTone

@[expose] public section

/-! # Finite spatial profiles multiplying the oscillatory mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}

lemma product_tone (hl : 0 < p.L) (hk : 0 < k) (hn : k < n) :
    mulX p (tone p k) (tone p n) =
      (Real.sqrt 2)⁻¹ • (tone p (n+k) + tone p (n-k)) := by
  apply values_ext hl
  intro x hx
  rw [value_mulX hl _ _ hx,value_smul,value_add hl,tone_value,tone_value,tone_value,tone_value,
    mode_mul,ite_eq_right hk.ne',ite_eq_right (hk.trans hn).ne',ite_eq_right hn.ne,ite_eq_left hn.le,Nat.add_comm k n,
    inv_mul_eq_div]

def beat (hl : 0 < p.L) (hγ : 0 < γ) (n j : ℕ) : X →L[ℝ] X :=
  (discrepancy p hγ n).comp ((mulXCLM p hl).flip (tone p (n+j)))

lemma beat_apply (hl : 0 < p.L) (hγ : 0 < γ) (n j : ℕ) (w : X) :
    beat hl hγ n j w = discrepancy p hγ n (mulX p w (tone p (n+j))) := by
  rw [← mulXCLM_apply p hl]; rfl

lemma beat_tone (hl : 0 < p.L) (hγ : 0 < γ) (j k : ℕ) :
    Tendsto (fun n => beat hl hγ n j (tone p k)) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · refine (tone_limit hl hγ (N:=fun n => n+j) (shifted_rate hl j)).congr' ?_
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [beat_apply]
    congr 1
    apply values_ext hl
    intro x hx
    simp only [value_mulX hl _ _ hx,tone_value,hk,mode_mul,ite_true]
  have hh := ((tone_limit hl hγ (N:=fun n => n+(j+k)) (shifted_rate hl (j+k))).add
    (tone_limit hl hγ (N:=fun n => n+j-k) (back_rate hl j k))).const_smul (Real.sqrt 2)⁻¹
  rw [add_zero,smul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [beat_apply,product_tone hl (Nat.pos_of_ne_zero hk) (by omega),map_smul,map_add,Nat.add_assoc]

lemma proj_expansion (p : Model) (w : X) (hk : 0 < k) :
    proj k w = ∑ i ∈ Finset.range k, coef p w i • tone p i := by
  ext j
  change coordCLM j (proj k w) = coordCLM j _
  rw [map_sum]
  have he (u : X) : coordCLM j u = u j := rfl
  simp only [he,proj_apply,tone,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  simp [hk.ne',coef,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (q_pos p j)).ne']

lemma beat_finite (hl : 0 < p.L) (hγ : 0 < γ) (j : ℕ) (w : X) (hk : 0 < k) :
    Tendsto (fun n => beat hl hγ n j (proj k w)) atTop (𝓝 0) := by
  simp only [proj_expansion p w hk,map_sum,map_smul]
  simpa using tendsto_finsetSum (Finset.range k) (fun i _ =>
    (beat_tone hl hγ j i).const_smul (coef p w i))

end FoldExit.Carrier
