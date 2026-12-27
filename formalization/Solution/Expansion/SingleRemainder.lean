module

public import Solution.Expansion.RelativeFit

public section

/-! # Vanishing relative mass for fast perturbations and index-zero slow perturbations -/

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

lemma unit_simple (p : Model) (hd : fast = true ∨ d = 0) (n : ℕ) (α ε : ℝ) :
    unitChange p fast d p.h n α ε = height p p.h n α ^ 2 * duration p n fast ε := by
  cases fast
  · have hd' := hd.resolve_left Bool.false_ne_true
    simp [unitChange,Separation.mass,duration,hd',div_eq_mul_inv]
  simp only [unitChange,Separation.mass,duration,ite_true]
  ring

lemma single_small (P : Base h x j α fast) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (ht : τ ∈ Ioc 0 θ) (hf : regularOn φ h.R)
    (hd : fast = true ∨ d = 0) :
    SmallError ip.rp.fc.fb.hL φ m x fast d j α τ N e := by
  obtain ⟨K,hK⟩ := gain_exists
  obtain ⟨L,hL⟩ := hessian_control hf
  let R := residualCost K (dissipation p B.b) h.L
  let C := integralCost (dissipation p B.b) h.L + 1
  let Y := waves p fast x j α ∘ N
  let cost := fun i => factor ip L R (N i) α * height p p.h (N i) α
  let Z := fun i => energyEnvelope p m x (Y i) (e i) fast p.h (N i) α
  have hl := ip.rp.fc.fb.hL
  have hp := P.live hn he ht
  have hR : 0 < R := residualCost_pos hK h.W.slope h.W.bound.pos
  have hc (i : ℕ) : 0 ≤ cost i :=
    mul_nonneg (factor_nn ip hL.pos hR _ _) (height_nn _ _ _ P.pos.le)
  have hm : ∀ᶠ i in atTop, Majorant (τ/e i) (Z i) :=
    hp.mono fun i hi => hi.toMotion.activity_majorant _ (hi.budget 0).1.1
  refine ⟨fun i t => cost i * Z i t,?_,?_⟩
  · filter_upwards [hp,hm] with i hi hm'
    exact ⟨hm'.left (hc i),fun _ ht' => fit_point hi hK hL hd ht'⟩
  have ht' := (factor_zero ip h.hh hn L R α).mul_const (2*C)
  rw [zero_mul] at ht'
  have hs := hn.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards [hp,hm,hs] with i hi hm' hni
    exact mul_nonneg (inv_pos.mpr (change_pos hl hni P.pos hi.param.1)).le
      (mass_nn hi.param.1.le hi.time (hm'.left (hc i)))
  filter_upwards [hp,hs] with i hi hni
  have hσ : 0 < unitSeq p fast d α N e i := change_pos hl hni P.pos hi.param.1
  rw [mass_left,inv_mul_le_iff₀ hσ]
  refine (mul_le_mul_of_nonneg_left hi.energy_mass (hc i)).trans_eq ?_
  rw [unitSeq,unit_simple p hd]
  unfold cost C
  ring

theorem single_trace (J : Upper.Context h) (P : Base h x j α fast)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2)) (hd : fast = true ∨ d = 0) :
    Responds P R₁ d (fun lam => effective ip.rp.fc.fb.hL m fast d lam j x) := by
  apply Principal.responds J P hw R₁
  intro N e lam hn he _ _ _ τ ht
  exact source_limit P hn he ht (single_small P hn he ht h.W.region.fast hd)
    (single_small P hn he ht h.W.region.slow hd)

end FoldExit.Expansion
