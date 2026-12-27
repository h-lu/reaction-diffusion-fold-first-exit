module

public import Solution.Positive.VectorIteration

@[expose] public section

/-! # Existence for the nonautonomous linear system with different diffusivities -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

open scoped NNReal

def rescale (ht : 0 ≤ T) (L : ℝ) (y : C(Icc 0 T, Input)) (s : ℝ) : Input :=
  Real.exp (2*L*s) • y (Set.projIcc 0 T ht s)

lemma rescale_cont (ht : 0 ≤ T) (L : ℝ) (y : C(Icc 0 T, Input)) :
    Continuous (rescale ht L y) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (y.continuous.comp continuous_projIcc)

def transform (p : Model) (he : 0 < ε) (ht : 0 ≤ T) (x : Input)
    (hc : ContinuousOn A₀ (Icc 0 T)) (L : ℝ)
    (y : C(Icc 0 T, Input)) : C(Icc 0 T, Input) :=
  let f := fun s => A₀ s (rescale ht L y s)
  have hf : ContinuousOn f (Icc 0 T) := hc.clm_apply (rescale_cont ht L y).continuousOn
  ⟨fun s => Real.exp (-(2*L)*s.val) • integrate p ε x f s.val,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      ((pair_cont p he.le ht x hf).comp_continuous continuous_subtype_val fun s => s.property)⟩

lemma contract (p : Model) (he : 0 < ε) (ht : 0 ≤ T) (x : Input)
    (hc : ContinuousOn A₀ (Icc 0 T)) (hl : 0 < L) (hb : ∀ t ∈ Icc 0 T, ‖A₀ t‖ ≤ L) :
    ContractingWith (1/2:ℝ≥0) (transform p he ht x hc L) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  rw [dist_eq_norm]
  dsimp only [transform,ContinuousMap.coe_mk]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  refine iteration_gap p he.le hl dist_nonneg
    (hc.clm_apply (rescale_cont ht L y).continuousOn)
    (hc.clm_apply (rescale_cont ht L z).continuousOn) ?_ t.property x
  intro s hs
  rw [← map_sub]
  apply ((A₀ s).le_of_opNorm_le (hb _ hs) _).trans
  rw [rescale,rescale,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ContinuousMap.dist_le dist_nonneg).mp le_rfl _) (Real.exp_pos _).le) hl.le

theorem linear_pair (p : Model) (he : 0 < ε) (ht : 0 ≤ T) (x : Input)
    (hc : ContinuousOn A₀ (Icc 0 T)) :
    ∃ Y : ℝ → Input, PairMild p ε 0 T x (fun t => A₀ t (Y t)) Y := by
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr ht⟩⟩
  have : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max L 1
  have hm : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hq := contract p he ht x hc hm fun s hs => (hL _ hs).trans (le_max_left _ _)
  obtain ⟨y,hy,_,_⟩ := hq.exists_fixedPoint 0 (edist_ne_top _ _)
  have h₁ := (rescale_cont ht M y).continuousOn (s:=Icc 0 T)
  refine ⟨rescale ht M y,he,ht,h₁,hc.clm_apply h₁,?_⟩
  intro t hmem
  have h := congrArg (fun z : C(Icc 0 T,Input) => z ⟨t,hmem⟩) hy
  have h' : Set.projIcc 0 T ht t = ⟨t,hmem⟩ := Set.projIcc_of_mem ht hmem
  change Real.exp (2*M*t) • y (Set.projIcc 0 T ht t) = _
  rw [h',← h]
  dsimp only [transform,ContinuousMap.coe_mk]
  rw [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
  rfl

end FoldExit.Positive
