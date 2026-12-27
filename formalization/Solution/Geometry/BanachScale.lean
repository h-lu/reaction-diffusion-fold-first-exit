module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Abstract Banach-Scale Smoothness Engine

Implements the linear Vanderbauwhede–van Gils Banach-scale implicit function
theorem and weighted backward history spaces `Hist Y := Iic (0 : ℝ) →ᵇ Y`:
- `norm_fderiv_diff_le_of_second_bound`, `norm_taylor_rem_of_D2`
- `BanachScale` and its induced scale on `P →L[ℝ] F η`
- `contDiffOn_linear_scale_fix`: `C^k` regularity of linear scale contractions
- `Hist`, `histMk`, `histEmbed`, `histScale`, `histEval0`, `constHistCLM`, `histPointwiseMul`
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff NNReal BoundedContinuousFunction

namespace FoldExit.Geometry

/-! ### Elementary Taylor remainder bounds -/

theorem norm_fderiv_diff_le_of_second_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {M : ℝ}
    (hS : Convex ℝ S) (_hM : 0 ≤ M)
    (hf' : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hD2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ :=
  hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf' z hz).hasFDerivAt.hasFDerivWithinAt) hD2 hx hy

theorem norm_taylor_rem_of_D2 {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {M : ℝ}
    (hS : Convex ℝ S) (hM : 0 ≤ M)
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hf' : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hD2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x h : E} (hx : x ∈ S) (hxh : x + h ∈ S) :
    ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ M * ‖h‖ ^ 2 := by
  let g : E → F := fun z => f z - fderiv ℝ f x z
  have hseg : Convex ℝ (segment ℝ x (x + h)) := convex_segment x (x + h)
  have hseg_sub : segment ℝ x (x + h) ⊆ S := hS.segment_subset hx hxh
  have hgd : ∀ z ∈ segment ℝ x (x + h),
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x (x + h)) z := fun z hz =>
    (((hf z (hseg_sub hz)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt).mono hseg_sub
  have hbd_seg : ∀ z ∈ segment ℝ x (x + h), ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖h‖ := by
    intro z hz
    have h1 := norm_fderiv_diff_le_of_second_bound hS hM hf' hD2 hx (hseg_sub hz)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hdiff : a • x + b • (x + h) - x = b • h := by
      have : a = 1 - b := by linarith
      rw [this, sub_smul, one_smul, smul_add]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hb] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg h) (by linarith)) hM)
  have hmv := hseg.norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hbd_seg
    (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  have heq_lhs : g (x + h) - g x = f (x + h) - f x - fderiv ℝ f x h := by
    simp only [g, map_add]; abel
  rw [heq_lhs, add_sub_cancel_left] at hmv
  linarith [show M * ‖h‖ * ‖h‖ = M * ‖h‖ ^ 2 by ring]

/-! ### Abstract Banach scale -/

/-- A family of Banach spaces indexed by `ℝ` with contractive compatible embeddings `J`. -/
structure BanachScale (F : ℝ → Type)
    [∀ η, NormedAddCommGroup (F η)] [∀ η, NormedSpace ℝ (F η)] [∀ η, CompleteSpace (F η)] where
  J : ∀ {α β : ℝ}, α ≤ β → (F α →L[ℝ] F β)
  norm_J_le : ∀ {α β : ℝ} (h : α ≤ β), ‖J h‖ ≤ 1
  J_refl : ∀ α : ℝ, J (le_refl α) = ContinuousLinearMap.id ℝ (F α)
  J_trans : ∀ {α β γ : ℝ} (h₁ : α ≤ β) (h₂ : β ≤ γ), (J h₂).comp (J h₁) = J (h₁.trans h₂)

/-- Post-composition with a fixed CLM as a CLM on `P →L[ℝ] E → P →L[ℝ] F`. -/
def postCompCLM {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : (P →L[ℝ] E) →L[ℝ] (P →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun (L : P →L[ℝ] E) => T.comp L
      map_add' := fun (L₁ L₂ : P →L[ℝ] E) => by ext p; simp
      map_smul' := fun r (L : P →L[ℝ] E) => by ext p; simp }
    ‖T‖ fun (L : P →L[ℝ] E) => ContinuousLinearMap.opNorm_comp_le T L

theorem postCompCLM_apply {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (L : P →L[ℝ] E) : postCompCLM T L = T.comp L := rfl

theorem norm_postCompCLM_le {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : ‖postCompCLM (P := P) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Post-composition lifted to a continuous linear map
`(E →L[ℝ] F) →L[ℝ] ((P →L[ℝ] E) →L[ℝ] (P →L[ℝ] F))`. -/
def postCompLiftCLM (P E F : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] F) →L[ℝ] ((P →L[ℝ] E) →L[ℝ] (P →L[ℝ] F)) :=
  LinearMap.mkContinuous
    { toFun := fun (T : E →L[ℝ] F) => postCompCLM (P := P) T
      map_add' := fun (T₁ T₂ : E →L[ℝ] F) => by
        ext (L : P →L[ℝ] E) (q : P); simp [postCompCLM_apply]
      map_smul' := fun r (T : E →L[ℝ] F) => by
        ext (L : P →L[ℝ] E) (q : P); simp [postCompCLM_apply] }
    1 fun (T : E →L[ℝ] F) => by
      rw [one_mul]; exact norm_postCompCLM_le (P := P) T

theorem postCompLiftCLM_apply {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (L : P →L[ℝ] E) : postCompLiftCLM P E F T L = T.comp L := rfl

/-- The induced Banach scale on `P →L[ℝ] F η`. -/
def BanachScale.clm (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : ℝ → Type} [∀ η, NormedAddCommGroup (F η)] [∀ η, NormedSpace ℝ (F η)]
    [∀ η, CompleteSpace (F η)] (S : BanachScale F) :
    BanachScale (fun η => P →L[ℝ] F η) where
  J h := postCompCLM (S.J h)
  norm_J_le h := (norm_postCompCLM_le (S.J h)).trans (S.norm_J_le h)
  J_refl α := by ext L p; simp [postCompCLM_apply, S.J_refl]
  J_trans h₁ h₂ := by
    ext L p
    have := congr_arg (fun T => T (L p)) (S.J_trans h₁ h₂)
    simpa [postCompCLM_apply] using this

/-- Fixed bilinear map `(T, v) ↦ (h ↦ T h v)`, using Mathlib's `flipₗᵢ`. -/
def evalApplyCLM (P E F : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (P →L[ℝ] (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (P →L[ℝ] F)) :=
  (ContinuousLinearMap.flipₗᵢ ℝ P E F).toLinearIsometry.toContinuousLinearMap

theorem evalApplyCLM_apply {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : P →L[ℝ] (E →L[ℝ] F)) (v : E) (h : P) :
    evalApplyCLM P E F T v h = T h v := rfl

/-! ### Linear scale contraction theorem -/

def linFix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) (b : E) : E :=
  have hc : ContractingWith (1 / 2 : NNReal) (fun v => A v + b) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact (A.le_opNorm (v₁ - v₂)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))⟩
  ContractingWith.fixedPoint (fun v => A v + b) hc

theorem linFix_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) (b : E) :
    linFix A hA b = A (linFix A hA b) + b := by
  have hc : ContractingWith (1 / 2 : NNReal) (fun v => A v + b) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact (A.le_opNorm (v₁ - v₂)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))⟩
  exact (ContractingWith.fixedPoint_isFixedPt hc).symm

theorem linFix_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) {b v : E} (hv : v = A v + b) :
    v = linFix A hA b := by
  have hc : ContractingWith (1 / 2 : NNReal) (fun w => A w + b) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact (A.le_opNorm (v₁ - v₂)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))⟩
  exact hc.fixedPoint_unique hv.symm

theorem norm_le_two_mul_of_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) {v r : E} (heq : v - A v = r) :
    ‖v‖ ≤ 2 * ‖r‖ := by
  have hv : v = r + A v := eq_add_of_sub_eq heq
  have h1 : ‖v‖ ≤ ‖r‖ + ‖A v‖ := by
    calc ‖v‖ = ‖r + A v‖ := congrArg (‖·‖) hv
      _ ≤ ‖r‖ + ‖A v‖ := norm_add_le r (A v)
  have h2 : ‖A v‖ ≤ (1 / 2) * ‖v‖ :=
    (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
  linarith

theorem norm_linFix_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) (b : E) :
    ‖linFix A hA b‖ ≤ 2 * ‖b‖ :=
  norm_le_two_mul_of_sub_le hA (sub_eq_of_eq_add' (linFix_eq A hA b))

private lemma scale_fix_compat {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : ℝ → Type} [∀ η, NormedAddCommGroup (F η)] [∀ η, NormedSpace ℝ (F η)]
    [∀ η, CompleteSpace (F η)] (S : BanachScale F)
    {U : Set P} {ηmin ηmax η₀ : ℝ}
    {A : P → ∀ η, F η →L[ℝ] F η}
    (hA_norm : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax, ‖A p η‖ ≤ 1 / 2)
    (hA_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
      α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
      (S.J h).comp (A p α) = (A p β).comp (S.J h))
    {B : P → ∀ η, F η}
    (hη₀ : ηmin ≤ η₀)
    (hB_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
      α ∈ Icc η₀ ηmax → β ∈ Icc η₀ ηmax → S.J h (B p α) = B p β)
    {V : P → ∀ η, F η}
    (hV_fix : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax, V p η = A p η (V p η) + B p η)
    {p : P} (hp : p ∈ U) {α β : ℝ} (h : α ≤ β)
    (hα : α ∈ Icc η₀ ηmax) (hβ : β ∈ Icc η₀ ηmax) :
    S.J h (V p α) = V p β := by
  have hα' : α ∈ Icc ηmin ηmax := ⟨hη₀.trans hα.1, hα.2⟩
  have hβ' : β ∈ Icc ηmin ηmax := ⟨hη₀.trans hβ.1, hβ.2⟩
  have h1 : S.J h (V p α) = A p β (S.J h (V p α)) + B p β := by
    have hfix := congr_arg (S.J h) (hV_fix p hp α hα')
    rw [map_add, hB_compat p hp α β h hα hβ] at hfix
    have hc := congr_arg (fun T => T (V p α)) (hA_compat p hp α β h hα' hβ')
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [hc] at hfix; exact hfix
  exact (linFix_unique (hA_norm p hp β hβ') h1).trans
    (linFix_unique (hA_norm p hp β hβ') (hV_fix p hp β hβ')).symm

private lemma pow_two_shift_eq (k : ℕ) :
    ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1 + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) =
      ((2 ^ (k + 2) - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have h2 : (2 ^ (k + 1) - 1) + 1 + (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega
  exact_mod_cast h2

/-- Linear scale contraction theorem: if `A p` is `C^k` as a map `U → (F α →L[ℝ] F β)` for
`α + Δ ≤ β` and `B p η` is `C^k` for `η ≥ η₀`, then the fixed point `V p η` is `C^k` on `U`
for `η ≥ η₀ + (2^(k+1) - 1) * Δ`. -/
theorem contDiffOn_linear_scale_fix :
    ∀ (k : ℕ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {F : ℝ → Type} [∀ η, NormedAddCommGroup (F η)] [∀ η, NormedSpace ℝ (F η)]
      [∀ η, CompleteSpace (F η)] (S : BanachScale F)
      {U : Set P} (_hU : IsOpen U) {ηmin ηmax η₀ Δ : ℝ}
      (_hη₀ : ηmin ≤ η₀) (_hΔ : 0 < Δ)
      (A : P → ∀ η, F η →L[ℝ] F η)
      (hA_norm : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax, ‖A p η‖ ≤ 1 / 2)
      (hA_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
        α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        (S.J h).comp (A p α) = (A p β).comp (S.J h))
      (hA_smooth : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        α + Δ ≤ β → ContDiffOn ℝ k (fun p => (S.J h).comp (A p α)) U)
      (B : P → ∀ η, F η)
      (hB_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
        α ∈ Icc η₀ ηmax → β ∈ Icc η₀ ηmax → S.J h (B p α) = B p β)
      (hB_smooth : ∀ η ∈ Icc η₀ ηmax, ContDiffOn ℝ k (fun p => B p η) U)
      (V : P → ∀ η, F η)
      (hV_fix : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax, V p η = A p η (V p η) + B p η),
      ∀ η ∈ Icc (η₀ + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * Δ) ηmax,
        ContDiffOn ℝ k (fun p => V p η) U := by
  intro k
  induction k with
  | zero =>
    intro P _ _ F _ _ _ S U _hU ηmin ηmax η₀ Δ hη₀ hΔ A hA_norm hA_compat hA_smooth B hB_compat hB_smooth V hV_fix η hη
    have hη_ge : η₀ + Δ ≤ η := by simpa using hη.1
    have hη_mem : η ∈ Icc ηmin ηmax := ⟨by linarith, hη.2⟩
    have hη₀_mem : η₀ ∈ Icc ηmin ηmax := ⟨hη₀, by linarith [hη.2]⟩
    have hstep : η₀ ≤ η := by linarith
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p₀ hp₀
    have hA_c := (contDiffOn_zero.mp (hA_smooth η₀ η hstep hη₀_mem hη_mem hη_ge)) p₀ hp₀
    have hB_c := (contDiffOn_zero.mp (hB_smooth η ⟨by linarith, hη.2⟩)) p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousWithinAt_iff.mp hA_c (ε / (4 * (‖V p₀ η₀‖ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousWithinAt_iff.mp hB_c (ε / 4) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist => ?_⟩
    have hres : (V p η - V p₀ η) - A p η (V p η - V p₀ η) =
        ((S.J hstep).comp (A p η₀) - (S.J hstep).comp (A p₀ η₀)) (V p₀ η₀) + (B p η - B p₀ η) := by
      have hv1 := sub_eq_of_eq_add' (hV_fix p hp η hη_mem)
      have hv2 := sub_eq_of_eq_add' (hV_fix p₀ hp₀ η hη_mem)
      have hvc := scale_fix_compat S hA_norm hA_compat hη₀ hB_compat hV_fix hp₀ hstep
        ⟨le_rfl, by linarith [hη.2]⟩ ⟨by linarith, hη.2⟩
      have hcp1 := congr_arg (fun T => T (V p₀ η₀)) (hA_compat p hp η₀ η hstep hη₀_mem hη_mem)
      have hcp2 := congr_arg (fun T => T (V p₀ η₀)) (hA_compat p₀ hp₀ η₀ η hstep hη₀_mem hη_mem)
      simp only [ContinuousLinearMap.comp_apply, sub_apply] at hcp1 hcp2 ⊢
      rw [hcp1, hcp2, hvc, map_sub]
      calc (V p η - V p₀ η) - (A p η (V p η) - A p η (V p₀ η))
          = (V p η - A p η (V p η)) - (V p₀ η - A p₀ η (V p₀ η)) +
            (A p η (V p₀ η) - A p₀ η (V p₀ η)) := by abel
        _ = A p η (V p₀ η) - A p₀ η (V p₀ η) + (B p η - B p₀ η) := by rw [hv1, hv2]; abel
    have hnorm := norm_le_two_mul_of_sub_le (hA_norm p hp η hη_mem) hres
    have hA_d : ‖((S.J hstep).comp (A p η₀) - (S.J hstep).comp (A p₀ η₀)) (V p₀ η₀)‖ ≤
        (ε / (4 * (‖V p₀ η₀‖ + 1))) * ‖V p₀ η₀‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := hd₁ hp (hdist.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at this; exact this.le
    have hA_lt : (ε / (4 * (‖V p₀ η₀‖ + 1))) * ‖V p₀ η₀‖ < ε / 4 := by
      have hpos : 0 < ‖V p₀ η₀‖ + 1 := by positivity
      calc (ε / (4 * (‖V p₀ η₀‖ + 1))) * ‖V p₀ η₀‖
          < (ε / (4 * (‖V p₀ η₀‖ + 1))) * (‖V p₀ η₀‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [hpos.ne']
    have hB_lt : ‖B p η - B p₀ η‖ < ε / 4 := by
      have := hd₂ hp (hdist.trans_le (min_le_right _ _))
      rwa [dist_eq_norm] at this
    rw [dist_eq_norm]
    have htri := norm_add_le
      (((S.J hstep).comp (A p η₀) - (S.J hstep).comp (A p₀ η₀)) (V p₀ η₀)) (B p η - B p₀ η)
    linarith
  | succ k ih =>
    intro P _ _ F _ _ _ S U hU ηmin ηmax η₀ Δ hη₀ hΔ A hA_norm hA_compat hA_smooth B hB_compat hB_smooth V hV_fix η hη
    set α₀ : ℝ := η₀ + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * Δ
    set η₁ : ℝ := α₀ + Δ
    have hα₀_ge : η₀ ≤ α₀ := by
      have : 0 ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * Δ := by positivity
      linarith
    have hη_ge_η₁_shift : η₁ + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * Δ ≤ η := by
      have h2r := pow_two_shift_eq k
      linarith [hη.1, show η₁ + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * Δ =
        η₀ + ((2 ^ (k + 2) - 1 : ℕ) : ℝ) * Δ by simp only [η₁, α₀]; nlinarith]
    have hη_ge_η₁Δ : η₁ + Δ ≤ η := by
      have hge1 : (1 : ℝ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
        have h1 : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
        exact_mod_cast (by omega : 1 ≤ 2 ^ (k + 1) - 1)
      nlinarith
    have hη₁_mem : η₁ ∈ Icc ηmin ηmax := ⟨by linarith, by linarith [hη.2]⟩
    have hα₀_mem : α₀ ∈ Icc ηmin ηmax := ⟨by linarith, by linarith [hη.2]⟩
    have hη_mem : η ∈ Icc ηmin ηmax := ⟨by linarith, hη.2⟩
    have hV_α₀_smooth : ContDiffOn ℝ k (fun p => V p α₀) U :=
      ih S hU hη₀ hΔ A hA_norm hA_compat
        (fun α β h hα hβ hstep => (hA_smooth α β h hα hβ hstep).of_le (by exact_mod_cast Nat.le_succ k))
        B hB_compat (fun η' hη' => (hB_smooth η' hη').of_le (by exact_mod_cast Nat.le_succ k))
        V hV_fix α₀ ⟨le_rfl, by linarith [hη.2]⟩
    let S' := S.clm P
    let A' : P → ∀ η', (P →L[ℝ] F η') →L[ℝ] (P →L[ℝ] F η') := fun p η' => postCompCLM (A p η')
    let B' : P → ∀ η', (P →L[ℝ] F η') := fun p η' =>
      if h : α₀ + Δ ≤ η' then
        evalApplyCLM P (F α₀) (F η')
          (fderiv ℝ (fun p' => (S.J (by linarith : α₀ ≤ η')).comp (A p' α₀)) p) (V p α₀) +
        fderiv ℝ (fun p' => B p' η') p
      else 0
    have hA'_norm : ∀ p ∈ U, ∀ η' ∈ Icc ηmin ηmax, ‖A' p η'‖ ≤ 1 / 2 := fun p hp η' hη' =>
      (norm_postCompCLM_le (A p η')).trans (hA_norm p hp η' hη')
    have hA'_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
        α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        (S'.J h).comp (A' p α) = (A' p β).comp (S'.J h) := by
      intro p hp α β h hα hβ; ext L q
      have := congr_arg (fun T => T (L q)) (hA_compat p hp α β h hα hβ)
      simpa [S', BanachScale.clm, A', postCompCLM_apply] using this
    have hA'_smooth : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        α + Δ ≤ β → ContDiffOn ℝ k (fun p => (S'.J h).comp (A' p α)) U := by
      intro α β h hα hβ hstep
      have hJ : ContDiffOn ℝ k (fun p => (S.J h).comp (A p α)) U :=
        (hA_smooth α β h hα hβ hstep).of_le (by exact_mod_cast Nat.le_succ k)
      have heq : (fun p => (S'.J h).comp (A' p α)) =
          postCompLiftCLM P (F α) (F β) ∘ fun p => (S.J h).comp (A p α) := by
        funext p; ext L q; simp [S', BanachScale.clm, A', postCompLiftCLM_apply, postCompCLM_apply]
      rw [heq]
      have hblm : IsBoundedLinearMap ℝ (postCompLiftCLM P (F α) (F β)) :=
        ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
          ⟨1, one_pos, fun T => by
            rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun L =>
              (ContinuousLinearMap.opNorm_comp_le T L)⟩⟩
      exact hblm.contDiff.comp_contDiffOn hJ
    have hB'_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
        α ∈ Icc η₁ ηmax → β ∈ Icc η₁ ηmax → S'.J h (B' p α) = B' p β := by
      intro p hp α β h hα hβ
      have hα_ge : α₀ + Δ ≤ α := hα.1
      have hβ_ge : α₀ + Δ ≤ β := by linarith
      have hα_mem : α ∈ Icc ηmin ηmax := ⟨by linarith, hα.2⟩
      have hβ_mem : β ∈ Icc ηmin ηmax := ⟨by linarith, hβ.2⟩
      ext q
      simp only [S', BanachScale.clm, postCompCLM_apply, B', hα_ge, hβ_ge, ↓reduceDIte,
        ContinuousLinearMap.comp_apply, map_add, add_apply, evalApplyCLM_apply]
      congr 1
      · have heqA : (fun p' => (S.J (by linarith : α₀ ≤ β)).comp (A p' α₀)) =
            (postCompCLM (P := F α₀) (S.J h)) ∘ (fun p' => (S.J (by linarith : α₀ ≤ α)).comp (A p' α₀)) := by
          funext p'; ext v
          have ht := congr_arg (fun T => T (A p' α₀ v)) (S.J_trans (by linarith : α₀ ≤ α) h)
          simpa [postCompCLM_apply] using ht.symm
        have hdA := ((hA_smooth α₀ α (by linarith) hα₀_mem hα_mem hα_ge).differentiableOn
          (by simp) p hp).differentiableAt (hU.mem_nhds hp)
        have hfd := (postCompCLM (P := F α₀) (S.J h)).hasFDerivAt.comp p hdA.hasFDerivAt
        rw [heqA, hfd.fderiv]; rfl
      · have heqB : (fun p' => B p' β) =ᶠ[𝓝 p] (S.J h) ∘ (fun p' => B p' α) :=
          eventually_of_mem (hU.mem_nhds hp) fun p' hp' =>
            (hB_compat p' hp' α β h ⟨by linarith, hα.2⟩ ⟨by linarith, hβ.2⟩).symm
        have hdB := ((hB_smooth α ⟨by linarith, hα.2⟩).differentiableOn
          (by simp) p hp).differentiableAt (hU.mem_nhds hp)
        have hfd := (S.J h).hasFDerivAt.comp p hdB.hasFDerivAt
        rw [heqB.fderiv_eq, hfd.fderiv]; rfl
    have hB'_smooth : ∀ η' ∈ Icc η₁ ηmax, ContDiffOn ℝ k (fun p => B' p η') U := by
      intro η' hη'
      have hge : α₀ + Δ ≤ η' := hη'.1
      have hη'_mem : η' ∈ Icc ηmin ηmax := ⟨by linarith, hη'.2⟩
      have hfdA : ContDiffOn ℝ k
          (fun p => fderiv ℝ (fun p' => (S.J (by linarith : α₀ ≤ η')).comp (A p' α₀)) p) U :=
        (hA_smooth α₀ η' (by linarith) hα₀_mem hη'_mem hge).fderiv_of_isOpen hU (le_refl _)
      have hfdB : ContDiffOn ℝ k (fun p => fderiv ℝ (fun p' => B p' η') p) U :=
        (hB_smooth η' ⟨by linarith, hη'.2⟩).fderiv_of_isOpen hU (le_refl _)
      have h1 : ContDiffOn ℝ k (fun p =>
          evalApplyCLM P (F α₀) (F η')
            (fderiv ℝ (fun p' => (S.J (by linarith : α₀ ≤ η')).comp (A p' α₀)) p)) U := by
        have hblm : IsBoundedLinearMap ℝ (evalApplyCLM P (F α₀) (F η')) :=
          ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
            ⟨1, one_pos, fun T => by
              rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v =>
                ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg v)) fun q => by
                  rw [evalApplyCLM_apply]
                  exact ((T q).le_opNorm v).trans
                    ((mul_le_mul_of_nonneg_right (T.le_opNorm q) (norm_nonneg v)).trans_eq (by ring))⟩⟩
        exact hblm.contDiff.comp_contDiffOn hfdA
      have hterm1 : ContDiffOn ℝ k (fun p =>
          evalApplyCLM P (F α₀) (F η')
            (fderiv ℝ (fun p' => (S.J (by linarith : α₀ ≤ η')).comp (A p' α₀)) p) (V p α₀)) U :=
        h1.clm_apply hV_α₀_smooth
      have heq : (fun p => B' p η') = fun p =>
          evalApplyCLM P (F α₀) (F η')
            (fderiv ℝ (fun p' => (S.J (by linarith : α₀ ≤ η')).comp (A p' α₀)) p) (V p α₀) +
          fderiv ℝ (fun p' => B p' η') p := funext fun p => dite_eq_left hge
      rw [heq]; exact hterm1.add hfdB
    let W : P → ∀ η', (P →L[ℝ] F η') := fun p η' =>
      if h : η' ∈ Icc ηmin ηmax ∧ p ∈ U then
        linFix (A' p η') (hA'_norm p h.2 η' h.1) (B' p η')
      else 0
    have hW_fix : ∀ p ∈ U, ∀ η' ∈ Icc ηmin ηmax, W p η' = A' p η' (W p η') + B' p η' :=
      fun p hp η' hη' => by
        simp only [W, hη', hp, and_self, ↓reduceDIte]
        exact linFix_eq (A' p η') (hA'_norm p hp η' hη') (B' p η')
    have hW_smooth : ContDiffOn ℝ k (fun p => W p η) U :=
      ih S' hU (by linarith : ηmin ≤ η₁) hΔ A' hA'_norm hA'_compat hA'_smooth
        B' hB'_compat hB'_smooth W hW_fix η ⟨hη_ge_η₁_shift, hη.2⟩
    have hderiv : ∀ p₀ ∈ U, HasFDerivAt (fun p => V p η) (W p₀ η) p₀ := by
      intro p₀ hp₀
      have hα₀_η : α₀ ≤ η := by linarith
      have hη₁_η : η₁ ≤ η := by linarith
      have hW_c : (S.J hη₁_η).comp (W p₀ η₁) = W p₀ η :=
        scale_fix_compat S' hA'_norm hA'_compat (by linarith : ηmin ≤ η₁) hB'_compat hW_fix
          hp₀ hη₁_η ⟨le_rfl, by linarith [hη.2]⟩ ⟨hη₁_η, hη.2⟩
      have hV_c : S.J hα₀_η (V p₀ α₀) = V p₀ η :=
        scale_fix_compat S hA_norm hA_compat hη₀ hB_compat hV_fix hp₀ hα₀_η
          ⟨hα₀_ge, by linarith [hη.2]⟩ ⟨by linarith, hη.2⟩
      have hdB : HasFDerivAt (fun p => B p η) (fderiv ℝ (fun p => B p η) p₀) p₀ :=
        (((hB_smooth η ⟨by linarith, hη.2⟩).differentiableOn
          (by simp) p₀ hp₀).differentiableAt (hU.mem_nhds hp₀)).hasFDerivAt
      have hdA₀ : HasFDerivAt (fun p => (S.J hα₀_η).comp (A p α₀))
          (fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀) p₀ :=
        (((hA_smooth α₀ η hα₀_η hα₀_mem hη_mem (by linarith)).differentiableOn
          (by simp) p₀ hp₀).differentiableAt (hU.mem_nhds hp₀)).hasFDerivAt
      have hA₁_cont : ContinuousAt (fun p => (S.J hη₁_η).comp (A p η₁)) p₀ :=
        (((hA_smooth η₁ η hη₁_η hη₁_mem hη_mem hη_ge_η₁Δ).continuousOn) p₀ hp₀).continuousAt
          (hU.mem_nhds hp₀)
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hB_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdB) (by positivity : 0 < c / 6)
      have hA₀_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdA₀)
        (show 0 < c / (6 * (‖V p₀ α₀‖ + 1)) by positivity)
      have hA₁_ev : ∀ᶠ h in 𝓝 (0 : P),
          ‖(S.J hη₁_η).comp (A (p₀ + h) η₁) - (S.J hη₁_η).comp (A p₀ η₁)‖ ≤
          c / (6 * (‖W p₀ η₁‖ + 1)) := by
        have ht : Tendsto (fun h : P => (S.J hη₁_η).comp (A (p₀ + h) η₁)) (𝓝 0)
            (𝓝 ((S.J hη₁_η).comp (A p₀ η₁))) :=
          hA₁_cont.tendsto.comp (show Tendsto (fun h : P => p₀ + h) (𝓝 0) (𝓝 p₀) by
            simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : P))))
        filter_upwards [Metric.tendsto_nhds.mp ht (c / (6 * (‖W p₀ η₁‖ + 1))) (by positivity)] with h hh
        rw [dist_eq_norm] at hh; exact hh.le
      have hU_ev : ∀ᶠ h in 𝓝 (0 : P), p₀ + h ∈ U := by
        have ht : Tendsto (fun h : P => p₀ + h) (𝓝 0) (𝓝 p₀) := by
          simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : P)))
        exact ht (hU.mem_nhds hp₀)
      filter_upwards [hU_ev, hB_ev, hA₀_ev, hA₁_ev] with h hp_h hB_b hA₀_b hA₁_b
      have hres : (V (p₀ + h) η - V p₀ η - W p₀ η h) -
          A (p₀ + h) η (V (p₀ + h) η - V p₀ η - W p₀ η h) =
          (B (p₀ + h) η - B p₀ η - fderiv ℝ (fun p => B p η) p₀ h) +
          ((S.J hα₀_η).comp (A (p₀ + h) α₀) - (S.J hα₀_η).comp (A p₀ α₀) -
            fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h) (V p₀ α₀) +
          ((S.J hη₁_η).comp (A (p₀ + h) η₁) - (S.J hη₁_η).comp (A p₀ η₁)) (W p₀ η₁ h) := by
        have hv1 := sub_eq_of_eq_add' (hV_fix (p₀ + h) hp_h η hη_mem)
        have hv2 := sub_eq_of_eq_add' (hV_fix p₀ hp₀ η hη_mem)
        have hw0 : W p₀ η h - A p₀ η (W p₀ η h) = B' p₀ η h := by
          have := congr_arg (fun L : P →L[ℝ] F η => L h) (sub_eq_of_eq_add' (hW_fix p₀ hp₀ η hη_mem))
          simpa [A', postCompCLM_apply] using this
        have hB'eq : B' p₀ η h =
            (fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h) (V p₀ α₀) +
            fderiv ℝ (fun p => B p η) p₀ h := by
          simp [B', dite_eq_left (by linarith : α₀ + Δ ≤ η), evalApplyCLM_apply]
        have hcp1 := congr_arg (fun T => T (V p₀ α₀)) (hA_compat (p₀ + h) hp_h α₀ η hα₀_η hα₀_mem hη_mem)
        have hcp2 := congr_arg (fun T => T (V p₀ α₀)) (hA_compat p₀ hp₀ α₀ η hα₀_η hα₀_mem hη_mem)
        have hcp3 := congr_arg (fun T => T (W p₀ η₁ h)) (hA_compat (p₀ + h) hp_h η₁ η hη₁_η hη₁_mem hη_mem)
        have hcp4 := congr_arg (fun T => T (W p₀ η₁ h)) (hA_compat p₀ hp₀ η₁ η hη₁_η hη₁_mem hη_mem)
        have hWc : S.J hη₁_η (W p₀ η₁ h) = W p₀ η h := congr_arg (fun L : P →L[ℝ] F η => L h) hW_c
        simp only [ContinuousLinearMap.comp_apply, sub_apply] at hcp1 hcp2 hcp3 hcp4 ⊢
        rw [hcp1, hcp2, hcp3, hcp4, hV_c, hWc]
        calc (V (p₀ + h) η - V p₀ η - W p₀ η h) - A (p₀ + h) η (V (p₀ + h) η - V p₀ η - W p₀ η h)
            = (V (p₀ + h) η - A (p₀ + h) η (V (p₀ + h) η)) -
              (V p₀ η - A p₀ η (V p₀ η)) -
              (W p₀ η h - A p₀ η (W p₀ η h)) +
              (A (p₀ + h) η (V p₀ η) - A p₀ η (V p₀ η)) +
              (A (p₀ + h) η (W p₀ η h) - A p₀ η (W p₀ η h)) := by
                simp only [map_sub]; abel
          _ = _ := by rw [hv1, hv2, hw0, hB'eq]; abel
      have hnorm := norm_le_two_mul_of_sub_le (hA_norm (p₀ + h) hp_h η hη_mem) hres
      have ht2 : ‖((S.J hα₀_η).comp (A (p₀ + h) α₀) - (S.J hα₀_η).comp (A p₀ α₀) -
          fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h) (V p₀ α₀)‖ ≤ (c / 6) * ‖h‖ := by
        calc _ ≤ ‖(S.J hα₀_η).comp (A (p₀ + h) α₀) - (S.J hα₀_η).comp (A p₀ α₀) -
              fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h‖ * ‖V p₀ α₀‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (c / (6 * (‖V p₀ α₀‖ + 1)) * ‖h‖) * ‖V p₀ α₀‖ :=
              mul_le_mul_of_nonneg_right hA₀_b (norm_nonneg _)
          _ ≤ (c / (6 * (‖V p₀ α₀‖ + 1)) * ‖h‖) * (‖V p₀ α₀‖ + 1) := by gcongr; linarith
          _ = (c / 6) * ‖h‖ := by
              have hpos : 0 < ‖V p₀ α₀‖ + 1 := by positivity
              field_simp [hpos.ne']
      have ht3 : ‖((S.J hη₁_η).comp (A (p₀ + h) η₁) - (S.J hη₁_η).comp (A p₀ η₁)) (W p₀ η₁ h)‖ ≤
          (c / 6) * ‖h‖ := by
        calc _ ≤ ‖(S.J hη₁_η).comp (A (p₀ + h) η₁) - (S.J hη₁_η).comp (A p₀ η₁)‖ * ‖W p₀ η₁ h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (c / (6 * (‖W p₀ η₁‖ + 1))) * (‖W p₀ η₁‖ * ‖h‖) :=
              mul_le_mul hA₁_b ((W p₀ η₁).le_opNorm h) (norm_nonneg _) (by positivity)
          _ ≤ (c / (6 * (‖W p₀ η₁‖ + 1))) * ((‖W p₀ η₁‖ + 1) * ‖h‖) := by gcongr; linarith
          _ = (c / 6) * ‖h‖ := by
              have hpos : 0 < ‖W p₀ η₁‖ + 1 := by positivity
              field_simp [hpos.ne']
      have htri1 := norm_add_le
        ((B (p₀ + h) η - B p₀ η - fderiv ℝ (fun p => B p η) p₀ h) +
          ((S.J hα₀_η).comp (A (p₀ + h) α₀) - (S.J hα₀_η).comp (A p₀ α₀) -
            fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h) (V p₀ α₀))
        (((S.J hη₁_η).comp (A (p₀ + h) η₁) - (S.J hη₁_η).comp (A p₀ η₁)) (W p₀ η₁ h))
      have htri2 := norm_add_le
        (B (p₀ + h) η - B p₀ η - fderiv ℝ (fun p => B p η) p₀ h)
        (((S.J hα₀_η).comp (A (p₀ + h) α₀) - (S.J hα₀_η).comp (A p₀ α₀) -
          fderiv ℝ (fun p => (S.J hα₀_η).comp (A p α₀)) p₀ h) (V p₀ α₀))
      linarith
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hderiv p hp).differentiableAt.differentiableWithinAt,
      by simp, hW_smooth.congr fun p hp => (hderiv p hp).fderiv⟩

/-! ### Weighted backward history spaces `Hist Y` -/

abbrev Hist (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Iic (0 : ℝ) →ᵇ Y

def histMk {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Iic (0 : ℝ) → Y) (hf : Continuous f) (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C) : Hist Y :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le (f x) (f y)).trans (by linarith [hb x, hb y])

theorem histMk_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Iic (0 : ℝ) → Y) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C)
    (t : Iic (0 : ℝ)) : histMk f hf C hC hb t = f t := rfl

theorem norm_histMk_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Iic (0 : ℝ) → Y) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C) :
    ‖histMk f hf C hC hb‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr hb

def histEmbed (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α β : ℝ} (h : α ≤ β) : Hist Y →L[ℝ] Hist Y :=
  LinearMap.mkContinuous
    { toFun := fun (w : Hist Y) => histMk (fun t => Real.exp ((β - α) * t.val) • w t)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul w.continuous)
        ‖w‖ (norm_nonneg w) fun t => by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (mul_le_of_le_one_left (norm_nonneg (w t))
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) t.property))).trans
            (BoundedContinuousFunction.norm_coe_le_norm w t)
      map_add' := fun (w₁ w₂ : Hist Y) => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_add (Real.exp ((β - α) * t.val)) (w₁ t) (w₂ t)
      map_smul' := fun r (w : Hist Y) => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_comm (Real.exp ((β - α) * t.val)) r (w t) }
    1 fun (w : Hist Y) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_histMk_le _ _ _ _ _

theorem histEmbed_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α β : ℝ} (h : α ≤ β) (w : Hist Y) (t : Iic (0 : ℝ)) :
    histEmbed Y h w t = Real.exp ((β - α) * t.val) • w t := rfl

def histScale (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    BanachScale (fun _ : ℝ => Hist Y) where
  J h := histEmbed Y h
  norm_J_le _ := LinearMap.mkContinuous_norm_le _ zero_le_one _
  J_refl _ := by ext w t; simp [histEmbed_apply]
  J_trans h₁ h₂ := by
    ext w t
    simp only [ContinuousLinearMap.comp_apply, histEmbed_apply, smul_smul, ← Real.exp_add]
    congr 2; ring

def histEval0 (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Hist Y →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun (w : Hist Y) => w ⟨0, mem_Iic.mpr le_rfl⟩
      map_add' := fun (_ _ : Hist Y) => rfl
      map_smul' := fun _ (_ : Hist Y) => rfl }
    1 fun (w : Hist Y) => by
      rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm w ⟨0, mem_Iic.mpr le_rfl⟩

theorem histEval0_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (w : Hist Y) :
    histEval0 Y w = w ⟨0, mem_Iic.mpr le_rfl⟩ := rfl

def constHistCLM (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (α : ℝ) (hα : 0 ≤ α) :
    P →L[ℝ] Hist P :=
  LinearMap.mkContinuous
    { toFun := fun (p : P) => histMk (fun t => Real.exp (α * t.val) • p)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const)
        ‖p‖ (norm_nonneg p) fun t => by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg p)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα t.property))
      map_add' := fun (p₁ p₂ : P) => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_add (Real.exp (α * t.val)) p₁ p₂
      map_smul' := fun r (p : P) => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_comm (Real.exp (α * t.val)) r p }
    1 fun (p : P) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_histMk_le _ _ _ _ _

theorem constHistCLM_apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (α : ℝ) (hα : 0 ≤ α) (p : P) (t : Iic (0 : ℝ)) :
    constHistCLM P α hα p t = Real.exp (α * t.val) • p := rfl

def histPointwiseMul (Z W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Hist (Z →L[ℝ] W) →L[ℝ] (Hist Z →L[ℝ] Hist W) :=
  LinearMap.mkContinuous
    { toFun := fun (A : Hist (Z →L[ℝ] W)) =>
        LinearMap.mkContinuous
          { toFun := fun (z : Hist Z) => histMk (fun t => (A t) (z t))
              (isBoundedBilinearMap_apply.continuous.comp (A.continuous.prodMk z.continuous))
              (‖A‖ * ‖z‖) (by positivity) fun t =>
                ((A t).le_opNorm (z t)).trans (mul_le_mul
                  (BoundedContinuousFunction.norm_coe_le_norm A t)
                  (BoundedContinuousFunction.norm_coe_le_norm z t)
                  (norm_nonneg _) (norm_nonneg _))
            map_add' := fun (z₁ z₂ : Hist Z) => by ext t; simp [histMk_apply]
            map_smul' := fun r (z : Hist Z) => by ext t; simp [histMk_apply] }
          ‖A‖ fun (z : Hist Z) => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            exact norm_histMk_le _ _ _ _ _
      map_add' := fun (A₁ A₂ : Hist (Z →L[ℝ] W)) => by
        ext (z : Hist Z) t; simp [histMk_apply]
      map_smul' := fun r (A : Hist (Z →L[ℝ] W)) => by
        ext (z : Hist Z) t; simp [histMk_apply] }
    1 fun (A : Hist (Z →L[ℝ] W)) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem histPointwiseMul_apply {Z W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Hist (Z →L[ℝ] W)) (z : Hist Z) (t : Iic (0 : ℝ)) :
    histPointwiseMul Z W A z t = (A t) (z t) := rfl

end FoldExit.Geometry
