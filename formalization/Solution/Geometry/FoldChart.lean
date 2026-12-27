module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Statement
public import Solution.Spectral.Scale
public import Solution.Geometry.Graph
public import Solution.Geometry.GraphInvariance
public import Solution.Geometry.FoldStatic
public import Solution.Geometry.FoldBounds

@[expose] public section

/-! # Static Fold Chart, Lower Branch, and Regularity (Lemma 3.2, Part III)

Constructs rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `hgtRaw`: solves `statRes n a (flat b + Q z) = 0` on `Icc (-V₀/2) (V₀/2)`, `C^5`, `hgt_{aa} ∈ [5/6, 11/2]`
- `foldRaw`: solves `∂_a hgtRaw a (Q z) = 0` on `Icc (-A₀/4) (A₀/4)`, `C^4`, `|foldRaw z| ≤ C_f * ‖z‖`
- `lowRaw`: unique lower root in `Icc (-A_c) (foldRaw (Q v))` (direct convexity + `to_localInverse`)
- `FoldChartParams`, `buildChart`, `chartOK_buildChart`, `branch_buildChart`, `roots_unique`
- `low_holder_half`, `low_lipschitz_away`, `hgt_min_lipschitz`
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff NNReal

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Abstract 1D uniform contraction IFT and 2nd-order implicit differentiation -/

private lemma avg_Q_eq_zero (z : X) : avg (Q z) = 0 := by
  change z 0 - flat (avg z) 0 = 0
  simp [avg, flat_apply]

private lemma Q_eq_self_of_avg_zero {z : X} (hz0 : avg z = 0) : Q z = z := by
  ext j; simp only [Q, lp.coeFn_sub, Pi.sub_apply, flat_apply]
  by_cases hj : j = 0 <;> simp [hj, hz0]

private lemma iteratedDeriv_two (f : ℝ → ℝ) (x : ℝ) : iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]

private lemma exists_unique_fixedPoint_Icc {f : ℝ → ℝ} {R θ : ℝ} (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmap : MapsTo f (Icc (-R) R) (Icc (-R) R))
    (hlip : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, |f y₁ - f y₂| ≤ θ * |y₁ - y₂|) :
    ∃! y ∈ Icc (-R) R, f y = y := by
  have : Nonempty (Icc (-R) R) := ⟨⟨0, by linarith, hR⟩⟩
  have : CompleteSpace (Icc (-R) R) := isClosed_Icc.completeSpace_coe
  let K : ℝ≥0 := ⟨θ, hθ0⟩
  have hK : K < 1 := by exact_mod_cast hθ1
  let g : Icc (-R) R → Icc (-R) R := fun y => ⟨f y.val, hmap y.property⟩
  have hcon : ContractingWith K g := ⟨hK, fun y₁ y₂ => by
    change edist (f y₁.val) (f y₂.val) ≤ (K : ENNReal) * edist y₁.val y₂.val
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by exact_mod_cast hθ0)]
    exact ENNReal.ofReal_le_ofReal (hlip y₁.val y₁.property y₂.val y₂.property)⟩
  exact ⟨(hcon.fixedPoint g).val, ⟨(hcon.fixedPoint g).property, congrArg Subtype.val hcon.fixedPoint_isFixedPt⟩,
    fun z ⟨hz_mem, hz_fix⟩ => congrArg Subtype.val (hcon.fixedPoint_unique (x := ⟨z, hz_mem⟩) (Subtype.ext hz_fix))⟩

def iftFix {E : Type*} (Φ : E × ℝ → ℝ) (R : ℝ) (x : E) : ℝ :=
  if h : ∃ y ∈ Icc (-R) R, Φ (x, y) = y then Classical.choose h else 0

private lemma iftFix_spec {E : Type*} {Φ : E × ℝ → ℝ} {R θ : ℝ} {x : E}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmap : MapsTo (fun y => Φ (x, y)) (Icc (-R) R) (Icc (-R) R))
    (hlip : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, |Φ (x, y₁) - Φ (x, y₂)| ≤ θ * |y₁ - y₂|) :
    iftFix Φ R x ∈ Icc (-R) R ∧ Φ (x, iftFix Φ R x) = iftFix Φ R x ∧
      ∀ y ∈ Icc (-R) R, Φ (x, y) = y → y = iftFix Φ R x := by
  obtain ⟨y₀, ⟨hy₀_m, hy₀_f⟩, hy₀_u⟩ := exists_unique_fixedPoint_Icc hR hθ0 hθ1 hmap hlip
  have hex : ∃ y ∈ Icc (-R) R, Φ (x, y) = y := ⟨y₀, hy₀_m, hy₀_f⟩
  have heq : iftFix Φ R x = y₀ := by
    rw [iftFix, dite_eq_left hex]
    exact hy₀_u _ (Classical.choose_spec hex)
  rw [heq]
  exact ⟨hy₀_m, hy₀_f, fun y hy hf => hy₀_u y ⟨hy, hf⟩⟩

attribute [irreducible] iftFix

private lemma iftFix_norm_le {E : Type*} {Φ : E × ℝ → ℝ} {R θ : ℝ} {x : E}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmap : MapsTo (fun y => Φ (x, y)) (Icc (-R) R) (Icc (-R) R))
    (hlip : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, |Φ (x, y₁) - Φ (x, y₂)| ≤ θ * |y₁ - y₂|) :
    |iftFix Φ R x| ≤ (1 - θ)⁻¹ * |Φ (x, 0)| := by
  have ⟨hm, hf, _⟩ := iftFix_spec hR hθ0 hθ1 hmap hlip
  have h1 : |iftFix Φ R x| ≤ θ * |iftFix Φ R x| + |Φ (x, 0)| := by
    have ht := abs_add_le (Φ (x, iftFix Φ R x) - Φ (x, 0)) (Φ (x, 0))
    rw [sub_add_cancel] at ht
    have hl := hlip _ hm 0 ⟨by linarith, hR⟩; rw [sub_zero] at hl
    rw [hf] at ht hl; linarith
  have hpos : 0 < 1 - θ := by linarith
  calc |iftFix Φ R x| = (1 - θ)⁻¹ * ((1 - θ) * |iftFix Φ R x|) := by field_simp [hpos.ne']
    _ ≤ (1 - θ)⁻¹ * |Φ (x, 0)| := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)

private lemma iftFix_sub_le {E : Type*} {Φ : E × ℝ → ℝ} {R θ : ℝ} {x₁ x₂ : E}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmap1 : MapsTo (fun y => Φ (x₁, y)) (Icc (-R) R) (Icc (-R) R))
    (hlip1 : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, |Φ (x₁, y₁) - Φ (x₁, y₂)| ≤ θ * |y₁ - y₂|)
    (hmap2 : MapsTo (fun y => Φ (x₂, y)) (Icc (-R) R) (Icc (-R) R))
    (hlip2 : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, |Φ (x₂, y₁) - Φ (x₂, y₂)| ≤ θ * |y₁ - y₂|) :
    |iftFix Φ R x₁ - iftFix Φ R x₂| ≤ (1 - θ)⁻¹ * |Φ (x₁, iftFix Φ R x₂) - Φ (x₂, iftFix Φ R x₂)| := by
  have ⟨hm1, hf1, _⟩ := iftFix_spec hR hθ0 hθ1 hmap1 hlip1
  have ⟨hm2, hf2, _⟩ := iftFix_spec hR hθ0 hθ1 hmap2 hlip2
  have h1 : |iftFix Φ R x₁ - iftFix Φ R x₂| ≤
      θ * |iftFix Φ R x₁ - iftFix Φ R x₂| + |Φ (x₁, iftFix Φ R x₂) - Φ (x₂, iftFix Φ R x₂)| := by
    have ht := abs_sub_le (iftFix Φ R x₁) (Φ (x₁, iftFix Φ R x₂)) (iftFix Φ R x₂)
    have hl := hlip1 _ hm1 _ hm2
    rw [hf1] at hl
    have heq2 : |Φ (x₁, iftFix Φ R x₂) - iftFix Φ R x₂| = |Φ (x₁, iftFix Φ R x₂) - Φ (x₂, iftFix Φ R x₂)| := by
      rw [hf2]
    linarith
  have hpos : 0 < 1 - θ := by linarith
  calc |iftFix Φ R x₁ - iftFix Φ R x₂|
      = (1 - θ)⁻¹ * ((1 - θ) * |iftFix Φ R x₁ - iftFix Φ R x₂|) := by field_simp [hpos.ne']
    _ ≤ (1 - θ)⁻¹ * |Φ (x₁, iftFix Φ R x₂) - Φ (x₂, iftFix Φ R x₂)| :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)

private def shearCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {d : ℝ} (hd : d ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E ℝ).prod (L.comp (ContinuousLinearMap.fst ℝ E ℝ) + d • ContinuousLinearMap.snd ℝ E ℝ))
    ((ContinuousLinearMap.fst ℝ E ℝ).prod (d⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ - L.comp (ContinuousLinearMap.fst ℝ E ℝ))))
    (fun ⟨x, y⟩ => by
      change (x, d⁻¹ * (L x + d * y - L x)) = (x, y)
      rw [add_sub_cancel_left]; congr 1; field_simp [hd])
    (fun ⟨x, w⟩ => by
      change (x, L x + d * (d⁻¹ * (w - L x))) = (x, w)
      congr 1; field_simp [hd]; ring)

private lemma implicit_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E × ℝ → ℝ} {f : E → ℝ} {x₀ : E} {m : ℕ} (hm : m ≠ 0)
    (hg_cd : ContDiffAt ℝ m g (x₀, f x₀))
    (hdy : deriv (fun y => g (x₀, y)) (f x₀) ≠ 0)
    (hf_cont : ContinuousAt f x₀)
    (hzero : ∀ᶠ x in 𝓝 x₀, g (x, f x) = 0) :
    ContDiffAt ℝ m f x₀ := by
  let H : E × ℝ → E × ℝ := fun q => (q.1, g q)
  have hH_cd : ContDiffAt ℝ m H (x₀, f x₀) := contDiffAt_fst.prodMk hg_cd
  have hgd : DifferentiableAt ℝ g (x₀, f x₀) := hg_cd.differentiableAt (by exact_mod_cast hm)
  let D : E × ℝ →L[ℝ] ℝ := fderiv ℝ g (x₀, f x₀)
  let L : E →L[ℝ] ℝ := D.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))
  have hd_eq : D (0, 1) = deriv (fun y => g (x₀, y)) (f x₀) :=
    (hgd.hasFDerivAt.comp_hasDerivAt (f x₀) ((hasDerivAt_const (f x₀) x₀).prodMk (hasDerivAt_id (f x₀)))).deriv.symm
  have hd : D (0, 1) ≠ 0 := hd_eq ▸ hdy
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := shearCLE L hd
  have hHeq : (e : E × ℝ →L[ℝ] E × ℝ) = (ContinuousLinearMap.fst ℝ E ℝ).prod D := by
    apply ContinuousLinearMap.ext; intro ⟨dx, dy⟩
    change (dx, L dx + D (0, 1) * dy) = (dx, D (dx, dy))
    congr 1
    have hsp : (dx, dy) = (dx, (0 : ℝ)) + dy • ((0 : E), (1 : ℝ)) := by ext <;> simp
    have hLdx : L dx = D (dx, 0) := rfl
    rw [hLdx]; conv_rhs => rw [hsp, map_add, map_smul, smul_eq_mul, mul_comm]
  have hH_fd : HasFDerivAt H (e : E × ℝ →L[ℝ] E × ℝ) (x₀, f x₀) := by
    rw [hHeq]; exact (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hgd.hasFDerivAt
  have hloc := hH_cd.to_localInverse hH_fd (by exact_mod_cast hm)
  have h0 : H (x₀, f x₀) = (x₀, 0) := by simp [H, hzero.self_of_nhds]
  rw [h0] at hloc
  have hcomp_cd : ContDiffAt ℝ m
      (fun x => (hH_cd.localInverse hH_fd (by exact_mod_cast hm) (x, 0)).2) x₀ :=
    contDiffAt_snd.comp x₀ (hloc.comp x₀ (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ)))))
  refine hcomp_cd.congr_of_eventuallyEq ?_
  have hleft := (hH_cd.hasStrictFDerivAt hH_fd (by exact_mod_cast hm)).eventually_left_inverse
  have hmap := (continuousAt_id.prodMk hf_cont).tendsto.eventually hleft
  filter_upwards [hmap, hzero] with x hx hz
  have hHx : H (x, f x) = (x, 0) := by simp [H, hz]
  dsimp only [id_eq] at hx
  rw [hHx] at hx
  exact congrArg Prod.snd hx.symm

lemma implicit_1d_d1_d2 {r : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {a₀ : ℝ}
    (hr_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => r q.1 q.2) (a₀, h a₀))
    (hh_cd : ContDiffAt ℝ 2 h a₀)
    (hzero : ∀ᶠ a in 𝓝 a₀, r a (h a) = 0)
    (hrb_ne : deriv (fun b => r a₀ b) (h a₀) ≠ 0) :
    let ra := deriv (fun a => r a (h a₀)) a₀
    let rb := deriv (fun b => r a₀ b) (h a₀)
    let D2 := fun da db : ℝ => iteratedDeriv 2 (fun t => r (a₀ + t * da) (h a₀ + t * db)) 0
    deriv h a₀ = -ra / rb ∧
    iteratedDeriv 2 h a₀ =
      -(D2 1 0 + (D2 1 1 - D2 1 0 - D2 0 1) * deriv h a₀ + D2 0 1 * (deriv h a₀) ^ 2) / rb := by
  intro ra rb D2
  let g : ℝ × ℝ → ℝ := fun q => r q.1 q.2
  have hev_d : ∀ᶠ a in 𝓝 a₀, DifferentiableAt ℝ g (a, h a) ∧ DifferentiableAt ℝ h a :=
    ((continuousAt_id.prodMk hh_cd.continuousAt).eventually
      ((hr_cd.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num))).and
      ((hh_cd.eventually (by norm_num)).mono fun a ha => ha.differentiableAt (by norm_num))
  have hD_line : ∀ da db : ℝ, D2 da db = fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (da, db) (da, db) := fun da db => by
    have hγ_d : ∀ t : ℝ, HasDerivAt (fun s => (a₀ + s * da, h a₀ + s * db)) (da, db) t := fun t =>
      (((hasDerivAt_id t).mul_const da).const_add a₀ |>.congr_deriv (one_mul da)).prodMk
        (((hasDerivAt_id t).mul_const db).const_add (h a₀) |>.congr_deriv (one_mul db))
    have h0eq : (a₀ + (0 : ℝ) * da, h a₀ + (0 : ℝ) * db) = (a₀, h a₀) := by simp
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        deriv (fun s => g (a₀ + s * da, h a₀ + s * db)) t =
          fderiv ℝ g (a₀ + t * da, h a₀ + t * db) (da, db) := by
      have hmem := (hγ_d 0).continuousAt.eventually (by
        dsimp only; rw [h0eq]; exact (hr_cd.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num))
      filter_upwards [hmem] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
    have hDg_d : DifferentiableAt ℝ (fderiv ℝ g) (a₀, h a₀) :=
      (hr_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hDR_line : HasDerivAt (fun s => fderiv ℝ g (a₀ + s * da, h a₀ + s * db))
        (fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (da, db)) 0 :=
      (h0eq ▸ hDg_d.hasFDerivAt : HasFDerivAt (fderiv ℝ g) _ _).comp_hasDerivAt 0 (hγ_d 0)
    have h2 : HasDerivAt (fun s => fderiv ℝ g (a₀ + s * da, h a₀ + s * db) (da, db))
        (fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (da, db) (da, db)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (da, db)).hasFDerivAt.comp_hasDerivAt 0 hDR_line
    change iteratedDeriv 2 (fun t => g (a₀ + t * da, h a₀ + t * db)) 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h2.congr_of_eventuallyEq h1).deriv
  have hd1_ev : ∀ᶠ a in 𝓝 a₀, fderiv ℝ g (a, h a) (1, deriv h a) = 0 := by
    filter_upwards [hzero.eventually_nhds, hev_d] with a haz ⟨hgd, hhd⟩
    have hcomp : HasDerivAt (fun x => g (x, h x)) (fderiv ℝ g (a, h a) (1, deriv h a)) a :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, h x)) a hgd.hasFDerivAt
        ((hasDerivAt_id a).prodMk hhd.hasDerivAt)
    have hconst : HasDerivAt (fun x => g (x, h x)) 0 a :=
      (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq haz
    exact hcomp.unique hconst
  have hra_eq : fderiv ℝ g (a₀, h a₀) (1, 0) = ra :=
    ((hr_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a₀
      ((hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ (h a₀)))).deriv.symm
  have hrb_eq : fderiv ℝ g (a₀, h a₀) (0, 1) = rb :=
    ((hr_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (h a₀)
      ((hasDerivAt_const (h a₀) a₀).prodMk (hasDerivAt_id (h a₀)))).deriv.symm
  have hd1_0 : ra + rb * deriv h a₀ = 0 := by
    have h0 := hd1_ev.self_of_nhds
    have hsp : ((1 : ℝ), deriv h a₀) = ((1 : ℝ), (0 : ℝ)) + deriv h a₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsp, map_add, map_smul, smul_eq_mul, hra_eq, hrb_eq, mul_comm] at h0; exact h0
  have hh1 : deriv h a₀ = -ra / rb := by rw [eq_div_iff hrb_ne]; linarith
  have hh2 : iteratedDeriv 2 h a₀ =
      -(D2 1 0 + (D2 1 1 - D2 1 0 - D2 0 1) * deriv h a₀ + D2 0 1 * (deriv h a₀) ^ 2) / rb := by
    have hDg_d : DifferentiableAt ℝ (fderiv ℝ g) (a₀, h a₀) :=
      (hr_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hpair_d : HasDerivAt (fun a : ℝ => (a, h a)) (1, deriv h a₀) a₀ :=
      (hasDerivAt_id a₀).prodMk (hh_cd.differentiableAt (by norm_num)).hasDerivAt
    have hh1_d : HasDerivAt (deriv h) (iteratedDeriv 2 h a₀) a₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hcd1 : ContDiffAt ℝ 1 (fun t => fderiv ℝ h t 1) a₀ :=
        (hh_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have h0 : fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (1, deriv h a₀) (1, deriv h a₀) +
        fderiv ℝ g (a₀, h a₀) (0, iteratedDeriv 2 h a₀) = 0 := by
      have hDf : HasDerivAt (fun a => fderiv ℝ g (a, h a))
          (fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (1, deriv h a₀)) a₀ :=
        hDg_d.hasFDerivAt.comp_hasDerivAt a₀ hpair_d
      have hclm := hDf.clm_apply ((hasDerivAt_const a₀ (1 : ℝ)).prodMk hh1_d)
      exact hclm.unique ((hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq hd1_ev)
    have hsym : fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (0, 1) (1, 0) :=
      (ContDiffAt.isSymmSndFDerivAt hr_cd (by simp)).eq (1, 0) (0, 1)
    have hlin : fderiv ℝ (fderiv ℝ g) (a₀, h a₀) (1, deriv h a₀) (1, deriv h a₀) =
        D2 1 0 + (D2 1 1 - D2 1 0 - D2 0 1) * deriv h a₀ + D2 0 1 * (deriv h a₀) ^ 2 := by
      set B := fderiv ℝ (fderiv ℝ g) (a₀, h a₀)
      have hv : ((1 : ℝ), deriv h a₀) = ((1 : ℝ), (0 : ℝ)) + deriv h a₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hv11 : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have h11 : D2 1 1 = B (1, 0) (1, 0) + 2 * B (1, 0) (0, 1) + B (0, 1) (0, 1) := by
        rw [hD_line 1 1, hv11]; simp only [map_add, add_apply, hsym]; ring
      rw [hD_line 1 0, hD_line 0 1, h11, hv]; simp only [map_add, map_smul, add_apply, smul_apply, hsym, smul_eq_mul]; ring
    have h2 : fderiv ℝ g (a₀, h a₀) (0, iteratedDeriv 2 h a₀) = rb * iteratedDeriv 2 h a₀ := by
      have hv : ((0 : ℝ), iteratedDeriv 2 h a₀) = iteratedDeriv 2 h a₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul, hrb_eq, mul_comm]
    rw [hlin, h2] at h0; rw [eq_div_iff hrb_ne]; linarith
  exact ⟨hh1, hh2⟩

/-! ### 2. `hgtRaw`: equilibrium curve solving `statRes n a (flat b + Q z) = 0` -/

def hgtStep {p : Model} (fb : FoldBoundsData p) (n : ℕ) : (ℝ × X) × ℝ → ℝ :=
  fun q => q.2 + statRes p fb.hL fb.gp n q.1.1 (flat q.2 + Q q.1.2)

def hgtRaw {p : Model} (fb : FoldBoundsData p) (n : ℕ) (a : ℝ) (z : X) : ℝ :=
  iftFix (hgtStep fb n) (fb.V₀ / 2) (a, z)

private lemma hgt_phi_spec {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    MapsTo (fun b => hgtStep fb n ((a, z), b)) (Icc (-(fb.V₀ / 2)) (fb.V₀ / 2)) (Icc (-(fb.V₀ / 2)) (fb.V₀ / 2)) ∧
    ∀ b₁ ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2), ∀ b₂ ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2),
      |hgtStep fb n ((a, z), b₁) - hgtStep fb n ((a, z), b₂)| ≤ (1 / 2) * |b₁ - b₂| := by
  let Φ : ℝ → ℝ := fun b => hgtStep fb n ((a, z), b)
  have hQz : ‖Q z‖ < fb.Z₀ := lt_of_le_of_lt (norm_Q_le z) hz
  have hQz0 : avg (Q z) = 0 := avg_Q_eq_zero z
  have hlip : ∀ b₁ ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2), ∀ b₂ ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2),
      |Φ b₁ - Φ b₂| ≤ (1 / 2) * |b₁ - b₂| := fun b₁ hb1 b₂ hb2 => by
    have hdiff : ∀ b ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2), DifferentiableAt ℝ Φ b := fun b hb => by
      have hb_lt : |b| < fb.V₀ := by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2, fb.hV₀_pos]
      have hrcd : ContDiffAt ℝ 5 (fun b' => statRes p fb.hL fb.gp n a (flat b' + Q z)) b :=
        (fb.hres_cd_az n a b (Q z) ha hb_lt hQz).comp b ((contDiffAt_const (c := (a, Q z))).prodMk contDiffAt_id)
      exact differentiableAt_id.add (hrcd.differentiableAt (by norm_num))
    have hbd : ∀ b ∈ Icc (-(fb.V₀ / 2)) (fb.V₀ / 2), ‖deriv Φ b‖ ≤ 1 / 2 := fun b hb => by
      have hb_lt : |b| < fb.V₀ := by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2, fb.hV₀_pos]
      have hrcd : ContDiffAt ℝ 5 (fun b' => statRes p fb.hL fb.gp n a (flat b' + Q z)) b :=
        (fb.hres_cd_az n a b (Q z) ha hb_lt hQz).comp b ((contDiffAt_const (c := (a, Q z))).prodMk contDiffAt_id)
      have hd : deriv Φ b = 1 + deriv (fun b' => statRes p fb.hL fb.gp n a (flat b' + Q z)) b :=
        ((hasDerivAt_id b).add (hrcd.differentiableAt (by norm_num)).hasDerivAt).deriv
      rw [hd, Real.norm_eq_abs, abs_le]
      have hdb := fb.hres_db n a b (Q z) ha hb_lt hQz hQz0
      constructor <;> linarith [hdb.1, hdb.2]
    have h := (convex_Icc (-(fb.V₀ / 2)) (fb.V₀ / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hbd hb2 hb1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hmap : MapsTo Φ (Icc (-(fb.V₀ / 2)) (fb.V₀ / 2)) (Icc (-(fb.V₀ / 2)) (fb.V₀ / 2)) := fun b hb => by
    have h0 : |Φ 0| ≤ fb.V₀ / 8 := by
      simpa only [Φ, hgtStep, zero_add, flat_zero] using fb.hres_az_small n a (Q z) ha hQz hQz0
    have hl := hlip b hb 0 ⟨by linarith [fb.hV₀_pos], by linarith [fb.hV₀_pos]⟩; rw [sub_zero] at hl
    have hb_abs : |b| ≤ fb.V₀ / 2 := abs_le.mpr hb
    have ht := abs_add_le (Φ b - Φ 0) (Φ 0); rw [sub_add_cancel] at ht
    exact abs_le.mp (by linarith [fb.hV₀_pos])
  exact ⟨hmap, hlip⟩

private lemma hgtRaw_spec {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    |hgtRaw fb n a z| ≤ fb.V₀ / 2 ∧
    statRes p fb.hL fb.gp n a (flat (hgtRaw fb n a z) + Q z) = 0 ∧
    ∀ b : ℝ, |b| ≤ fb.V₀ / 2 → statRes p fb.hL fb.gp n a (flat b + Q z) = 0 → b = hgtRaw fb n a z := by
  have ⟨hmap, hlip⟩ := hgt_phi_spec fb n ha hz
  have ⟨hm, hf, hu⟩ := iftFix_spec (Φ := hgtStep fb n) (by linarith [fb.hV₀_pos]) (by norm_num) (by norm_num) hmap hlip
  exact ⟨abs_le.mpr hm,
    by
      dsimp only [hgtStep] at hf
      rw [show iftFix (hgtStep fb n) (fb.V₀ / 2) (a, z) = hgtRaw fb n a z from rfl] at hf
      linarith,
    fun b hb hres => hu b (abs_le.mp hb) (by dsimp only [hgtStep]; linarith)⟩

private lemma hgtRaw_abs_le_quarter {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    |hgtRaw fb n a z| ≤ fb.V₀ / 4 := by
  have ⟨hmap, hlip⟩ := hgt_phi_spec fb n ha hz
  have h := iftFix_norm_le (Φ := hgtStep fb n) (by linarith [fb.hV₀_pos]) (by norm_num) (by norm_num) hmap hlip
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have h0 : |statRes p fb.hL fb.gp n a (Q z)| ≤ fb.V₀ / 8 :=
    fb.hres_az_small n a (Q z) ha (lt_of_le_of_lt (norm_Q_le z) hz) (avg_Q_eq_zero z)
  have heq : hgtStep fb n ((a, z), 0) = statRes p fb.hL fb.gp n a (Q z) := by
    dsimp only [hgtStep]; rw [zero_add, flat_zero, zero_add]
  rw [heq] at h; change |hgtRaw fb n a z| ≤ _ at h; linarith

private lemma hgtRaw_zero {p : Model} (fb : FoldBoundsData p) (n : ℕ) : hgtRaw fb n 0 0 = 0 := by
  have hspec := hgtRaw_spec fb n (by rw [abs_zero]; exact fb.hA₀_pos) (by rw [norm_zero]; exact fb.hZ₀_pos)
  exact (hspec.2.2 0 (by rw [abs_zero]; linarith [fb.hV₀_pos])
    (by rw [Q_eq_self_of_avg_zero (by simp [avg]), add_zero, flat_zero]; exact fb.hres_zero n)).symm

private lemma hgtRaw_lip_z {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z₁ z₂ : X} (ha : |a| < fb.A₀) (hz₁ : ‖z₁‖ < fb.Z₀) (hz₂ : ‖z₂‖ < fb.Z₀) :
    |hgtRaw fb n a z₁ - hgtRaw fb n a z₂| ≤ 2 * fb.C_z * ‖z₁ - z₂‖ := by
  have ⟨hm1, hl1⟩ := hgt_phi_spec fb n ha hz₁
  have ⟨hm2, hl2⟩ := hgt_phi_spec fb n ha hz₂
  have h := iftFix_sub_le (Φ := hgtStep fb n) (by linarith [fb.hV₀_pos]) (by norm_num) (by norm_num) hm1 hl1 hm2 hl2
  have hb2 : |hgtRaw fb n a z₂| < fb.V₀ := by linarith [(hgtRaw_spec fb n ha hz₂).1, fb.hV₀_pos]
  have hdz := fb.hres_lip_z n a (hgtRaw fb n a z₂) (Q z₁) (Q z₂) ha hb2
    (lt_of_le_of_lt (norm_Q_le z₁) hz₁) (lt_of_le_of_lt (norm_Q_le z₂) hz₂) (avg_Q_eq_zero z₁) (avg_Q_eq_zero z₂)
  have hQsub : ‖Q z₁ - Q z₂‖ ≤ ‖z₁ - z₂‖ := by
    rw [← QCLM_eq_Q z₁, ← QCLM_eq_Q z₂, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _
  change |hgtRaw fb n a z₁ - hgtRaw fb n a z₂| ≤
    (1 - (1 / 2 : ℝ))⁻¹ * |hgtStep fb n ((a, z₁), hgtRaw fb n a z₂) - hgtStep fb n ((a, z₂), hgtRaw fb n a z₂)| at h
  dsimp only [hgtStep] at h
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, add_sub_add_left_eq_sub] at h
  have := mul_le_mul_of_nonneg_left hQsub fb.hC_z_pos.le
  linarith

private lemma hgtRaw_lip_a {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a₁ a₂ : ℝ} {z : X} (ha₁ : |a₁| < fb.A₀) (ha₂ : |a₂| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    |hgtRaw fb n a₁ z - hgtRaw fb n a₂ z| ≤ (1 / (16 * fb.C_2)) * |a₁ - a₂| := by
  have ⟨hm1, hl1⟩ := hgt_phi_spec fb n ha₁ hz
  have ⟨hm2, hl2⟩ := hgt_phi_spec fb n ha₂ hz
  have h := iftFix_sub_le (Φ := hgtStep fb n) (by linarith [fb.hV₀_pos]) (by norm_num) (by norm_num) hm1 hl1 hm2 hl2
  have hb2 : |hgtRaw fb n a₂ z| < fb.V₀ := by linarith [(hgtRaw_spec fb n ha₂ hz).1, fb.hV₀_pos]
  have hQz : ‖Q z‖ < fb.Z₀ := lt_of_le_of_lt (norm_Q_le z) hz
  have hdiff : ∀ a ∈ Ioo (-fb.A₀) fb.A₀,
      DifferentiableAt ℝ (fun a' => statRes p fb.hL fb.gp n a' (flat (hgtRaw fb n a₂ z) + Q z)) a := fun a ha =>
    ((fb.hres_cd_az n a (hgtRaw fb n a₂ z) (Q z) (abs_lt.mpr ha) hb2 hQz).comp a
      ((contDiffAt_id.prodMk (contDiffAt_const (c := Q z))).prodMk
        (contDiffAt_const (c := hgtRaw fb n a₂ z)))).differentiableAt (by norm_num)
  have hmv := (convex_Ioo (-fb.A₀) fb.A₀).norm_image_sub_le_of_norm_deriv_le hdiff
    (fun a ha => by rw [Real.norm_eq_abs]; exact fb.hres_da_small n a (hgtRaw fb n a₂ z) (Q z) (abs_lt.mpr ha) hb2 hQz (avg_Q_eq_zero z))
    (abs_lt.mp ha₂) (abs_lt.mp ha₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  change |hgtRaw fb n a₁ z - hgtRaw fb n a₂ z| ≤
    (1 - (1 / 2 : ℝ))⁻¹ * |hgtStep fb n ((a₁, z), hgtRaw fb n a₂ z) - hgtStep fb n ((a₂, z), hgtRaw fb n a₂ z)| at h
  dsimp only [hgtStep] at h
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, add_sub_add_left_eq_sub] at h
  have hpos : 0 < fb.C_2 := by linarith [fb.hC_2_ge]
  have h1 : 2 * (1 / (32 * fb.C_2)) = 1 / (16 * fb.C_2) := by field_simp [hpos.ne']; ring
  calc |hgtRaw fb n a₁ z - hgtRaw fb n a₂ z|
      ≤ 2 * (1 / (32 * fb.C_2) * |a₁ - a₂|) := h.trans (mul_le_mul_of_nonneg_left hmv (by norm_num))
    _ = 2 * (1 / (32 * fb.C_2)) * |a₁ - a₂| := by ring
    _ = 1 / (16 * fb.C_2) * |a₁ - a₂| := by rw [h1]

private lemma hgtRaw_contDiffAt {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => hgtRaw fb n q.1 q.2) (a, z) := by
  have hb_lt : |hgtRaw fb n a z| < fb.V₀ := by linarith [(hgtRaw_spec fb n ha hz).1, fb.hV₀_pos]
  have hQz : ‖Q z‖ < fb.Z₀ := lt_of_le_of_lt (norm_Q_le z) hz
  have hdy : deriv (fun b => statRes p fb.hL fb.gp n a (flat b + Q z)) (hgtRaw fb n a z) ≠ 0 := by
    linarith [(fb.hres_db n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz (avg_Q_eq_zero z)).2]
  have hcont : ContinuousAt (fun q : ℝ × X => hgtRaw fb n q.1 q.2) (a, z) := by
    rw [Metric.continuousAt_iff]; intro ε hε
    have hL_pos : 0 < 1 / (16 * fb.C_2) + 2 * fb.C_z := by have := fb.hC_2_ge; have := fb.hC_z_pos; positivity
    let δ := min (min (fb.A₀ - |a|) (fb.Z₀ - ‖z‖)) (ε / (1 / (16 * fb.C_2) + 2 * fb.C_z))
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hL_pos)
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hq
    have hqa : |q.1 - a| < δ := lt_of_le_of_lt (le_max_left _ _) hq
    have hqz : ‖q.2 - z‖ < δ := lt_of_le_of_lt (le_max_right _ _) hq
    have hqa_lt : |q.1| < fb.A₀ := by
      have htri : |q.1| ≤ |a| + |q.1 - a| := by simpa [add_sub_cancel] using abs_add_le a (q.1 - a)
      have hδA : δ ≤ fb.A₀ - |a| := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hqz_lt : ‖q.2‖ < fb.Z₀ := by
      have htri : ‖q.2‖ ≤ ‖z‖ + ‖q.2 - z‖ := by simpa [add_sub_cancel] using norm_add_le z (q.2 - z)
      have hδZ : δ ≤ fb.Z₀ - ‖z‖ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    rw [Real.dist_eq]
    have htri := abs_sub_le (hgtRaw fb n q.1 q.2) (hgtRaw fb n q.1 z) (hgtRaw fb n a z)
    have h1 := hgtRaw_lip_z fb n hqa_lt hqz_lt hz
    have h2 := hgtRaw_lip_a fb n hqa_lt ha hz
    have h3 : (1 / (16 * fb.C_2) + 2 * fb.C_z) * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le).trans_eq (mul_div_cancel₀ ε hL_pos.ne')
    have h1' : |hgtRaw fb n q.1 q.2 - hgtRaw fb n q.1 z| ≤ 2 * fb.C_z * δ :=
      h1.trans (mul_le_mul_of_nonneg_left hqz.le (by have := fb.hC_z_pos; positivity))
    have h2' : |hgtRaw fb n q.1 z - hgtRaw fb n a z| ≤ (1 / (16 * fb.C_2)) * δ :=
      h2.trans (mul_le_mul_of_nonneg_left hqa.le (by have := fb.hC_2_ge; positivity))
    have hlt_strict : 2 * fb.C_z * ‖q.2 - z‖ + (1 / (16 * fb.C_2)) * |q.1 - a| <
        (1 / (16 * fb.C_2) + 2 * fb.C_z) * δ := by
      have hp1 : 0 < 1 / (16 * fb.C_2) := by have := fb.hC_2_ge; positivity
      have hp2 : 0 < 2 * fb.C_z := by have := fb.hC_z_pos; positivity
      nlinarith
    calc |hgtRaw fb n q.1 q.2 - hgtRaw fb n a z|
        ≤ 2 * fb.C_z * ‖q.2 - z‖ + (1 / (16 * fb.C_2)) * |q.1 - a| := by linarith
      _ < (1 / (16 * fb.C_2) + 2 * fb.C_z) * δ := hlt_strict
      _ ≤ ε := h3
  have hg_cd : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => statRes p fb.hL fb.gp n q.1.1 (flat q.2 + Q q.1.2))
      ((a, z), hgtRaw fb n a z) := by
    have h0 := fb.hres_cd_az n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz
    have hQ_cd : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => Q q.1.2) ((a, z), hgtRaw fb n a z) := by
      have h1 : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => QCLM q.1.2) ((a, z), hgtRaw fb n a z) :=
        (QCLM.contDiff.contDiffAt.of_le le_top).comp _ (contDiffAt_snd.comp _ contDiffAt_fst)
      have heq : (fun q : (ℝ × X) × ℝ => QCLM q.1.2) = fun q : (ℝ × X) × ℝ => Q q.1.2 :=
        funext fun q => QCLM_eq_Q q.1.2
      exact heq ▸ h1
    have hmap : ContDiffAt ℝ 5 (fun q : (ℝ × X) × ℝ => ((q.1.1, Q q.1.2), q.2)) ((a, z), hgtRaw fb n a z) :=
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk hQ_cd).prodMk contDiffAt_snd
    have hcomp := h0.comp ((a, z), hgtRaw fb n a z) hmap
    exact hcomp
  have hzero : ∀ᶠ q : ℝ × X in 𝓝 (a, z), statRes p fb.hL fb.gp n q.1 (flat (hgtRaw fb n q.1 q.2) + Q q.2) = 0 := by
    have h1 : ∀ᶠ q : ℝ × X in 𝓝 (a, z), |q.1| < fb.A₀ :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds ha)
    have h2 : ∀ᶠ q : ℝ × X in 𝓝 (a, z), ‖q.2‖ < fb.Z₀ :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hz)
    filter_upwards [h1, h2] with q hq1 hq2
    exact (hgtRaw_spec fb n hq1 hq2).2.1
  exact implicit_contDiffAt (by norm_num) hg_cd hdy hcont hzero

private lemma hgtRaw_d1_d2 {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fb.A₀) (hz : ‖z‖ < fb.Z₀) :
    |deriv (fun a' => hgtRaw fb n a' z) a| ≤ 1 / (16 * fb.C_2) ∧
    iteratedDeriv 2 (fun a' => hgtRaw fb n a' z) a ∈ Icc (5 / 6 : ℝ) (11 / 2) := by
  have hb_lt : |hgtRaw fb n a z| < fb.V₀ := by linarith [(hgtRaw_spec fb n ha hz).1, fb.hV₀_pos]
  have hQz : ‖Q z‖ < fb.Z₀ := lt_of_le_of_lt (norm_Q_le z) hz
  have hQz0 : avg (Q z) = 0 := avg_Q_eq_zero z
  let r : ℝ → ℝ → ℝ := fun a' b' => statRes p fb.hL fb.gp n a' (flat b' + Q z)
  have hr_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => r q.1 q.2) (a, hgtRaw fb n a z) :=
    ((fb.hres_cd_az n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz).comp (a, hgtRaw fb n a z)
      ((contDiffAt_fst.prodMk (contDiffAt_const (c := Q z))).prodMk contDiffAt_snd)).of_le (by norm_num)
  have hh_cd : ContDiffAt ℝ 2 (fun a' => hgtRaw fb n a' z) a :=
    ((hgtRaw_contDiffAt fb n ha hz).comp a (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).of_le (by norm_num)
  have hzero : ∀ᶠ a' in 𝓝 a, r a' (hgtRaw fb n a' z) = 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with a' ha'
    exact (hgtRaw_spec fb n ha' hz).2.1
  have hrb := fb.hres_db n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz hQz0
  have hrb_ne : deriv (fun b' => r a b') (hgtRaw fb n a z) ≠ 0 := by linarith [hrb.2]
  obtain ⟨hh1, hh2⟩ := implicit_1d_d1_d2 hr_cd hh_cd hzero hrb_ne
  have hra := fb.hres_da_small n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz hQz0
  have hC2_pos : 0 < fb.C_2 := by linarith [fb.hC_2_ge]
  have hh1_bd : |deriv (fun a' => hgtRaw fb n a' z) a| ≤ 1 / (16 * fb.C_2) := by
    rw [hh1, abs_div, abs_neg]
    have h1 : |deriv (fun b' => r a b') (hgtRaw fb n a z)| ≥ 1 / 2 := by
      rw [abs_of_neg (by linarith [hrb.2])]; linarith [hrb.2]
    have hpos : 0 < |deriv (fun b' => r a b') (hgtRaw fb n a z)| := by linarith
    rw [div_le_iff₀ hpos]
    calc _ ≤ 1 / (32 * fb.C_2) := hra
      _ = 1 / (16 * fb.C_2) * (1 / 2) := by field_simp [hC2_pos.ne']; ring
      _ ≤ 1 / (16 * fb.C_2) * |deriv (fun b' => r a b') (hgtRaw fb n a z)| :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hD10 := fb.hres_daa n a (hgtRaw fb n a z) (Q z) ha hb_lt hQz hQz0
  have hD10_eq : iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0 =
      iteratedDeriv 2 (fun a' => r a' (hgtRaw fb n a z)) a := by
    let f : ℝ → ℝ := fun a' => r a' (hgtRaw fb n a z)
    have hfn : (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) = fun t => f (t + a) :=
      funext fun t => by simp [f, add_comm]
    have h1 := congrFun (iteratedDeriv_comp_add_const 2 f a) 0
    rw [zero_add] at h1; rw [hfn, h1]
  have hD11 := fb.hres_d2_line n a (hgtRaw fb n a z) 1 1 (Q z) ha hb_lt hQz hQz0 (by norm_num) (by norm_num)
  have hD01 := fb.hres_d2_line n a (hgtRaw fb n a z) 0 1 (Q z) ha hb_lt hQz hQz0 (by norm_num) (by norm_num)
  have hD10_abs := fb.hres_d2_line n a (hgtRaw fb n a z) 1 0 (Q z) ha hb_lt hQz hQz0 (by norm_num) (by norm_num)
  set d := deriv (fun a' => hgtRaw fb n a' z) a
  have hd_le1 : |d| ≤ 1 := hh1_bd.trans (by rw [div_le_one (by positivity)]; linarith [fb.hC_2_ge])
  have hpert : |(iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 1)) 0 -
      iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0 -
      iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0) * d +
      iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0 * d ^ 2| ≤ 1 / 4 := by
    have h1 : |iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 1)) 0 -
        iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0 -
        iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0| ≤ 3 * fb.C_2 := by
      have ht1 := abs_sub (iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 1)) 0 -
        iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0)
        (iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0)
      have ht2 := abs_sub (iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 1)) 0)
        (iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0)
      linarith
    have hd2 : d ^ 2 ≤ |d| := by
      rw [← sq_abs]; nlinarith [abs_nonneg d]
    calc _ ≤ 3 * fb.C_2 * |d| + fb.C_2 * d ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg d)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg d)]; exact mul_le_mul_of_nonneg_right hD01 (sq_nonneg d)
      _ ≤ 4 * fb.C_2 * |d| := by nlinarith
      _ ≤ 4 * fb.C_2 * (1 / (16 * fb.C_2)) := mul_le_mul_of_nonneg_left hh1_bd (by positivity)
      _ = 1 / 4 := by field_simp [hC2_pos.ne']; ring
  rw [abs_le] at hpert
  set num := iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0 +
    (iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 1)) 0 -
      iteratedDeriv 2 (fun t => r (a + t * 1) (hgtRaw fb n a z + t * 0)) 0 -
      iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0) * d +
    iteratedDeriv 2 (fun t => r (a + t * 0) (hgtRaw fb n a z + t * 1)) 0 * d ^ 2
  have hnum_lo : 5 / 4 ≤ num := by linarith [hD10.1, hD10_eq, hpert.1]
  have hnum_hi : num ≤ 11 / 4 := by linarith [hD10.2, hD10_eq, hpert.2]
  have hneg_rb : -deriv (fun b' => r a b') (hgtRaw fb n a z) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [hrb.2], by linarith [hrb.1]⟩
  have hh2_eq : iteratedDeriv 2 (fun a' => hgtRaw fb n a' z) a =
      num / (-deriv (fun b' => r a b') (hgtRaw fb n a z)) := by
    rw [hh2, ← neg_div_neg_eq, neg_neg]
  rw [hh2_eq]
  have hden_pos : 0 < -deriv (fun b' => r a b') (hgtRaw fb n a z) := by linarith [hneg_rb.1]
  refine ⟨hh1_bd, ?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]; nlinarith [hneg_rb.2]
  · rw [div_le_iff₀ hden_pos]; nlinarith [hneg_rb.1]

private lemma hgtRaw_da_zero_le {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fb.Z₀) :
    |deriv (fun a' => hgtRaw fb n a' z) 0| ≤ 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ := by
  have ha0 : |(0 : ℝ)| < fb.A₀ := by rw [abs_zero]; exact fb.hA₀_pos
  have hb_lt : |hgtRaw fb n 0 z| < fb.V₀ := by linarith [(hgtRaw_spec fb n ha0 hz).1, fb.hV₀_pos]
  have hQz : ‖Q z‖ < fb.Z₀ := lt_of_le_of_lt (norm_Q_le z) hz
  have hQz0 : avg (Q z) = 0 := avg_Q_eq_zero z
  let r : ℝ → ℝ → ℝ := fun a' b' => statRes p fb.hL fb.gp n a' (flat b' + Q z)
  have hr_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => r q.1 q.2) (0, hgtRaw fb n 0 z) :=
    ((fb.hres_cd_az n 0 (hgtRaw fb n 0 z) (Q z) ha0 hb_lt hQz).comp (0, hgtRaw fb n 0 z)
      ((contDiffAt_fst.prodMk (contDiffAt_const (c := Q z))).prodMk contDiffAt_snd)).of_le (by norm_num)
  have hh_cd : ContDiffAt ℝ 2 (fun a' => hgtRaw fb n a' z) 0 :=
    ((hgtRaw_contDiffAt fb n ha0 hz).comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).of_le (by norm_num)
  have hzero : ∀ᶠ a' in 𝓝 (0 : ℝ), r a' (hgtRaw fb n a' z) = 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha0)] with a' ha'
    exact (hgtRaw_spec fb n ha' hz).2.1
  have hrb := fb.hres_db n 0 (hgtRaw fb n 0 z) (Q z) ha0 hb_lt hQz hQz0
  have hrb_ne : deriv (fun b' => r 0 b') (hgtRaw fb n 0 z) ≠ 0 := by linarith [hrb.2]
  have hh1 := (implicit_1d_d1_d2 hr_cd hh_cd hzero hrb_ne).1
  have hra0 := fb.hres_da_zero n (hgtRaw fb n 0 z) (Q z) hb_lt hQz hQz0
  have hh0_le : |hgtRaw fb n 0 z| ≤ 2 * fb.C_z * ‖z‖ := by
    have h := hgtRaw_lip_z fb n ha0 hz (by rw [norm_zero]; exact fb.hZ₀_pos)
    rwa [hgtRaw_zero, sub_zero, sub_zero] at h
  have h1 : |deriv (fun b' => r 0 b') (hgtRaw fb n 0 z)| ≥ 1 / 2 := by
    rw [abs_of_neg (by linarith [hrb.2])]; linarith [hrb.2]
  rw [hh1, abs_div, abs_neg, div_le_iff₀ (by linarith)]
  have hQ_le := norm_Q_le z
  have hbound : |deriv (fun a' => r a' (hgtRaw fb n 0 z)) 0| ≤ fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ :=
    hra0.trans (by have := mul_le_mul_of_nonneg_left (add_le_add hh0_le hQ_le) fb.hC_a0_pos.le; linarith)
  calc |deriv (fun a' => r a' (hgtRaw fb n 0 z)) 0|
      ≤ fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ := hbound
    _ = 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ * (1 / 2) := by ring
    _ ≤ 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ * |deriv (fun b' => r 0 b') (hgtRaw fb n 0 z)| :=
        mul_le_mul_of_nonneg_left h1 (by have := fb.hC_a0_pos; have := fb.hC_z_pos; positivity)

/-! ### 3. `foldRaw`: unique minimum of `a ↦ hgtRaw fb n a (Q z)` -/

def foldStep {p : Model} (fb : FoldBoundsData p) (n : ℕ) : X × ℝ → ℝ :=
  fun q => q.2 - (1 / 6) * deriv (fun a' => hgtRaw fb n a' q.1) q.2

def foldRaw {p : Model} (fb : FoldBoundsData p) (n : ℕ) (z : X) : ℝ :=
  iftFix (foldStep fb n) (fb.A₀ / 4) z

private lemma fold_phi_spec {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fb.Z₀)
    (hz_sm : 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ ≤ (3 / 16) * fb.A₀) :
    MapsTo (fun a => foldStep fb n (z, a)) (Icc (-(fb.A₀ / 4)) (fb.A₀ / 4)) (Icc (-(fb.A₀ / 4)) (fb.A₀ / 4)) ∧
    ∀ a₁ ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4), ∀ a₂ ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4),
      |foldStep fb n (z, a₁) - foldStep fb n (z, a₂)| ≤ (7 / 8) * |a₁ - a₂| := by
  let Φ : ℝ → ℝ := fun a => foldStep fb n (z, a)
  have hlip : ∀ a₁ ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4), ∀ a₂ ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4),
      |Φ a₁ - Φ a₂| ≤ (7 / 8) * |a₁ - a₂| := fun a₁ ha1 a₂ ha2 => by
    have hdiff : ∀ a ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4), DifferentiableAt ℝ Φ a := fun a ha => by
      have ha_lt : |a| < fb.A₀ := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, fb.hA₀_pos]
      have hcd : ContDiffAt ℝ 5 (fun a' => hgtRaw fb n a' z) a :=
        (hgtRaw_contDiffAt fb n ha_lt hz).comp a (contDiffAt_id.prodMk (contDiffAt_const (c := z)))
      have hd_cd : ContDiffAt ℝ 4 (fun t => fderiv ℝ (fun a' => hgtRaw fb n a' z) t 1) a :=
        (hcd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const
      exact differentiableAt_id.sub ((hd_cd.differentiableAt (by norm_num)).const_mul (1 / 6))
    have hbd : ∀ a ∈ Icc (-(fb.A₀ / 4)) (fb.A₀ / 4), ‖deriv Φ a‖ ≤ 7 / 8 := fun a ha => by
      have ha_lt : |a| < fb.A₀ := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, fb.hA₀_pos]
      have hcd : ContDiffAt ℝ 5 (fun a' => hgtRaw fb n a' z) a :=
        (hgtRaw_contDiffAt fb n ha_lt hz).comp a (contDiffAt_id.prodMk (contDiffAt_const (c := z)))
      have hd_cd : ContDiffAt ℝ 4 (fun t => fderiv ℝ (fun a' => hgtRaw fb n a' z) t 1) a :=
        (hcd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const
      have hdd : HasDerivAt (deriv (fun a' => hgtRaw fb n a' z)) (iteratedDeriv 2 (fun a' => hgtRaw fb n a' z) a) a := by
        rw [iteratedDeriv_two]; exact (hd_cd.differentiableAt (by norm_num)).hasDerivAt
      have hΦd : deriv Φ a = 1 - (1 / 6) * iteratedDeriv 2 (fun a' => hgtRaw fb n a' z) a :=
        ((hasDerivAt_id a).sub (hdd.const_mul (1 / 6))).deriv
      rw [hΦd, Real.norm_eq_abs, abs_le]
      have h2 := (hgtRaw_d1_d2 fb n ha_lt hz).2
      constructor <;> linarith [h2.1, h2.2]
    have h := (convex_Icc (-(fb.A₀ / 4)) (fb.A₀ / 4)).norm_image_sub_le_of_norm_deriv_le hdiff hbd ha2 ha1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hmap : MapsTo Φ (Icc (-(fb.A₀ / 4)) (fb.A₀ / 4)) (Icc (-(fb.A₀ / 4)) (fb.A₀ / 4)) := fun a ha => by
    have h0 : |Φ 0| ≤ fb.A₀ / 32 := by
      have hd0 := hgtRaw_da_zero_le fb n hz
      have : Φ 0 = -(1 / 6) * deriv (fun a' => hgtRaw fb n a' z) 0 := by simp [Φ, foldStep]
      rw [this, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      linarith
    have hl := hlip a ha 0 ⟨by linarith [fb.hA₀_pos], by linarith [fb.hA₀_pos]⟩; rw [sub_zero] at hl
    have ht := abs_add_le (Φ a - Φ 0) (Φ 0); rw [sub_add_cancel] at ht
    exact abs_le.mp (by linarith [abs_le.mpr ha])
  exact ⟨hmap, hlip⟩

private lemma foldRaw_spec {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fb.Z₀)
    (hz_sm : 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ ≤ (3 / 16) * fb.A₀) :
    |foldRaw fb n z| ≤ fb.A₀ / 4 ∧
    deriv (fun a' => hgtRaw fb n a' z) (foldRaw fb n z) = 0 ∧
    ∀ a : ℝ, |a| ≤ fb.A₀ / 4 → deriv (fun a' => hgtRaw fb n a' z) a = 0 → a = foldRaw fb n z := by
  have ⟨hmap, hlip⟩ := fold_phi_spec fb n hz hz_sm
  have ⟨hm, hf, hu⟩ := iftFix_spec (Φ := foldStep fb n) (by linarith [fb.hA₀_pos]) (by norm_num) (by norm_num) hmap hlip
  exact ⟨abs_le.mpr hm, by dsimp only [foldRaw, foldStep] at hf ⊢; linarith,
    fun a ha hda => hu a (abs_le.mp ha) (by dsimp only [foldStep]; linarith)⟩

private lemma foldRaw_zero {p : Model} (fb : FoldBoundsData p) (n : ℕ) : foldRaw fb n 0 = 0 := by
  have hsm0 : 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖(0 : X)‖ ≤ (3 / 16) * fb.A₀ := by
    rw [norm_zero, mul_zero]; linarith [fb.hA₀_pos]
  have ⟨_, _, hu⟩ := foldRaw_spec fb n (by rw [norm_zero]; exact fb.hZ₀_pos) hsm0
  have hd0 : deriv (fun a' => hgtRaw fb n a' 0) 0 = 0 := by
    have h := hgtRaw_da_zero_le fb n (by rw [norm_zero]; exact fb.hZ₀_pos)
    rw [norm_zero, mul_zero] at h; exact abs_nonpos_iff.mp h
  exact (hu 0 (by rw [abs_zero]; linarith [fb.hA₀_pos]) hd0).symm

private lemma foldRaw_contDiffAt {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fb.Z₀)
    (hz_sm : 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ < (3 / 16) * fb.A₀) :
    ContDiffAt ℝ 4 (foldRaw fb n) z := by
  let g : X × ℝ → ℝ := fun q => fderiv ℝ (fun q' : ℝ × X => hgtRaw fb n q'.1 q'.2) (q.2, q.1) (1, 0)
  have hg_eq : ∀ z' a', |a'| < fb.A₀ → ‖z'‖ < fb.Z₀ → g (z', a') = deriv (fun a => hgtRaw fb n a z') a' := by
    intro z' a' ha' hz'
    have hcd := (hgtRaw_contDiffAt fb n ha' hz').differentiableAt (by norm_num)
    exact (hcd.hasFDerivAt.comp_hasDerivAt a' ((hasDerivAt_id a').prodMk (hasDerivAt_const a' z'))).deriv.symm
  have ⟨ha_le, hda0, _⟩ := foldRaw_spec fb n hz hz_sm.le
  have ha_lt : |foldRaw fb n z| < fb.A₀ := by linarith [fb.hA₀_pos]
  have hg_cd : ContDiffAt ℝ 4 g (z, foldRaw fb n z) := by
    have hH := hgtRaw_contDiffAt fb n ha_lt hz
    have hDf : ContDiffAt ℝ 4 (fderiv ℝ (fun q' : ℝ × X => hgtRaw fb n q'.1 q'.2)) (foldRaw fb n z, z) :=
      hH.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)
    exact (hDf.comp (z, foldRaw fb n z) (contDiffAt_snd.prodMk contDiffAt_fst)).clm_apply
      (contDiffAt_const (c := ((1 : ℝ), (0 : X))))
  have hdy : deriv (fun a => g (z, a)) (foldRaw fb n z) ≠ 0 := by
    have hev : (fun a => g (z, a)) =ᶠ[𝓝 (foldRaw fb n z)] deriv (fun a' => hgtRaw fb n a' z) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha_lt)] with a ha
      exact hg_eq z a ha hz
    rw [hev.deriv_eq]
    have h2 : deriv (deriv (fun a' => hgtRaw fb n a' z)) (foldRaw fb n z) ∈ Icc (5 / 6 : ℝ) (11 / 2) := by
      have h := (hgtRaw_d1_d2 fb n ha_lt hz).2
      rwa [iteratedDeriv_two] at h
    linarith [h2.1]
  have hcont : ContinuousAt (foldRaw fb n) z := by
    have hgc : ContinuousAt (fun z' => g (z', foldRaw fb n z)) z :=
      ContinuousAt.comp (g := g) (f := fun z' : X => (z', foldRaw fb n z))
        hg_cd.continuousAt (continuousAt_id.prodMk continuousAt_const)
    rw [Metric.continuousAt_iff]; intro ε hε
    have hg0 : g (z, foldRaw fb n z) = 0 := by rw [hg_eq z _ ha_lt hz]; exact hda0
    have hev1 : ∀ᶠ z' in 𝓝 z, |g (z', foldRaw fb n z)| < (3 / 4) * ε :=
      (continuous_abs.continuousAt.comp hgc).eventually (by
        change ∀ᶠ y in 𝓝 |g (z, foldRaw fb n z)|, y < (3 / 4) * ε; rw [hg0, abs_zero]; exact gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ z' in 𝓝 z, ‖z'‖ < fb.Z₀ ∧ 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z'‖ < (3 / 16) * fb.A₀ :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).and
        ((continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds hz_sm))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
    refine ⟨δ, hδ, fun z' hz' => ?_⟩
    obtain ⟨hg', hz'Z, hz'sm⟩ := hball z' hz'
    have ⟨hm1, hl1⟩ := fold_phi_spec fb n hz'Z hz'sm.le
    have ⟨hm2, hl2⟩ := fold_phi_spec fb n hz hz_sm.le
    have hsub := iftFix_sub_le (Φ := foldStep fb n) (by linarith [fb.hA₀_pos]) (by norm_num) (by norm_num) hm1 hl1 hm2 hl2
    have heq_d : deriv (fun a' => hgtRaw fb n a' z') (foldRaw fb n z) = g (z', foldRaw fb n z) :=
      (hg_eq z' _ ha_lt hz'Z).symm
    change |foldRaw fb n z' - foldRaw fb n z| ≤
      (1 - (7 / 8 : ℝ))⁻¹ * |foldStep fb n (z', foldRaw fb n z) - foldStep fb n (z, foldRaw fb n z)| at hsub
    dsimp only [foldStep] at hsub
    rw [show (1 - (7 / 8 : ℝ))⁻¹ = 8 by norm_num, hda0, mul_zero, sub_zero, heq_d,
      show foldRaw fb n z - (1 / 6) * g (z', foldRaw fb n z) - foldRaw fb n z = -(1 / 6) * g (z', foldRaw fb n z) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)] at hsub
    rw [Real.dist_eq]; linarith
  have hzero : ∀ᶠ z' in 𝓝 z, g (z', foldRaw fb n z') = 0 := by
    have h1 := continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
    have h2 := (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds hz_sm)
    filter_upwards [h1, h2] with z' hz' hz'sm
    have ⟨ha'le, hda', _⟩ := foldRaw_spec fb n hz' hz'sm.le
    rw [hg_eq z' _ (by linarith [fb.hA₀_pos]) hz']; exact hda'
  exact implicit_contDiffAt (by norm_num) hg_cd hdy hcont hzero

/-! ### 4. Rank-uniform chart parameters, convexity estimates, and `lowRaw` -/

private lemma strict_convex_quad {f : ℝ → ℝ} {a₀ a : ℝ} {L U : ℝ}
    (hL : 0 ≤ L) (_hU : L ≤ U)
    (hcd : ∀ x ∈ uIcc a₀ a, ContDiffAt ℝ 2 f x)
    (hd0 : deriv f a₀ = 0)
    (hd2 : ∀ x ∈ uIcc a₀ a, iteratedDeriv 2 f x ∈ Icc L U) :
    (L / 2) * (a - a₀) ^ 2 ≤ f a - f a₀ ∧ f a - f a₀ ≤ (U / 2) * (a - a₀) ^ 2 := by
  have hstep : ∀ x ∈ uIcc a₀ a,
      L * |x - a₀| ≤ |deriv f x| ∧ |deriv f x| ≤ U * |x - a₀| := fun x hx => by
    have hsub : ∀ t ∈ uIcc a₀ x, t ∈ uIcc a₀ a := fun t ht =>
      (convex_uIcc a₀ a).ordConnected.uIcc_subset left_mem_uIcc hx ht
    have hdiff : ∀ t ∈ uIcc a₀ x, DifferentiableAt ℝ (deriv f) t := fun t ht => by
      have hc := hcd t (hsub t ht)
      exact ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    by_cases hxa : a₀ ≤ x
    · have hlo : L * (x - a₀) ≤ deriv f x - deriv f a₀ :=
        (convex_Icc a₀ x).mul_sub_le_image_sub_of_le_deriv
          (fun t ht => (hdiff t (by rwa [uIcc_of_le hxa])).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_le hxa]; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (hsub t (by rw [uIcc_of_le hxa]; exact Ioo_subset_Icc_self ht))
            rwa [iteratedDeriv_two] at this |> And.left)
          a₀ (left_mem_Icc.mpr hxa) x (right_mem_Icc.mpr hxa) hxa
      have hhi : deriv f x - deriv f a₀ ≤ U * (x - a₀) :=
        (convex_Icc a₀ x).image_sub_le_mul_sub_of_deriv_le
          (fun t ht => (hdiff t (by rwa [uIcc_of_le hxa])).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_le hxa]; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (hsub t (by rw [uIcc_of_le hxa]; exact Ioo_subset_Icc_self ht))
            rwa [iteratedDeriv_two] at this |> And.right)
          a₀ (left_mem_Icc.mpr hxa) x (right_mem_Icc.mpr hxa) hxa
      rw [hd0, sub_zero] at hlo hhi
      have hnn : 0 ≤ x - a₀ := sub_nonneg.mpr hxa
      rw [abs_of_nonneg hnn, abs_of_nonneg (by nlinarith)]; exact ⟨hlo, hhi⟩
    · push Not at hxa
      have hxa' : x ≤ a₀ := hxa.le
      have hlo : L * (a₀ - x) ≤ deriv f a₀ - deriv f x :=
        (convex_Icc x a₀).mul_sub_le_image_sub_of_le_deriv
          (fun t ht => (hdiff t (by rwa [uIcc_of_ge hxa'])).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_ge hxa']; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (hsub t (by rw [uIcc_of_ge hxa']; exact Ioo_subset_Icc_self ht))
            rwa [iteratedDeriv_two] at this |> And.left)
          x (left_mem_Icc.mpr hxa') a₀ (right_mem_Icc.mpr hxa') hxa'
      have hhi : deriv f a₀ - deriv f x ≤ U * (a₀ - x) :=
        (convex_Icc x a₀).image_sub_le_mul_sub_of_deriv_le
          (fun t ht => (hdiff t (by rwa [uIcc_of_ge hxa'])).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_ge hxa']; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (hsub t (by rw [uIcc_of_ge hxa']; exact Ioo_subset_Icc_self ht))
            rwa [iteratedDeriv_two] at this |> And.right)
          x (left_mem_Icc.mpr hxa') a₀ (right_mem_Icc.mpr hxa') hxa'
      rw [hd0, zero_sub] at hlo hhi
      have hnn : 0 ≤ a₀ - x := sub_nonneg.mpr hxa'
      rw [abs_sub_comm, abs_of_nonneg hnn, abs_of_nonpos (by nlinarith)]; exact ⟨hlo, hhi⟩
  have hfc : ∀ x ∈ uIcc a₀ a, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hcd x hx).differentiableAt (by norm_num)).hasDerivAt
  have hgc : ContinuousOn (deriv f) (uIcc a₀ a) := fun x hx =>
    (((hcd x hx).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hftc : ∫ x in a₀..a, deriv f x = f a - f a₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hfc (hgc.intervalIntegrable)
  by_cases ha : a₀ ≤ a
  · have hsign : ∀ x ∈ Icc a₀ a, L * (x - a₀) ≤ deriv f x ∧ deriv f x ≤ U * (x - a₀) := fun x hx => by
      have hs := hstep x (by rwa [uIcc_of_le ha])
      have hnn : 0 ≤ x - a₀ := sub_nonneg.mpr hx.1
      rw [abs_of_nonneg hnn] at hs
      have hdiff : ∀ t ∈ Icc a₀ x, DifferentiableAt ℝ (deriv f) t := fun t ht => by
        have hc := hcd t (by rw [uIcc_of_le ha]; exact ⟨ht.1, ht.2.trans hx.2⟩)
        exact ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
      have hpos : 0 ≤ deriv f x := by
        have h := (convex_Icc a₀ x).mul_sub_le_image_sub_of_le_deriv
          (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (by rw [uIcc_of_le ha]; exact ⟨ht.1.le, ht.2.le.trans hx.2⟩)
            exact (iteratedDeriv_two f t ▸ this.1))
          a₀ (left_mem_Icc.mpr hx.1) x (right_mem_Icc.mpr hx.1) hx.1
        rw [hd0, sub_zero] at h; nlinarith
      rwa [abs_of_nonneg hpos] at hs
    have hi_lo : ∫ x in a₀..a, L * (x - a₀) = (L / 2) * (a - a₀) ^ 2 := by
      have h : ∫ x in a₀..a, L * (x - a₀) = (L / 2) * (a - a₀) ^ 2 - (L / 2) * (a₀ - a₀) ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => (L / 2) * (x - a₀) ^ 2) (f' := fun x => L * (x - a₀))
          (fun x _ => ((((hasDerivAt_id x).sub_const a₀).pow 2).const_mul (L / 2)).congr_deriv (by
            change L / 2 * ((2 : ℕ) * (x - a₀) ^ 1 * 1) = L * (x - a₀); push_cast; ring))
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      linarith [h]
    have hi_hi : ∫ x in a₀..a, U * (x - a₀) = (U / 2) * (a - a₀) ^ 2 := by
      have h : ∫ x in a₀..a, U * (x - a₀) = (U / 2) * (a - a₀) ^ 2 - (U / 2) * (a₀ - a₀) ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => (U / 2) * (x - a₀) ^ 2) (f' := fun x => U * (x - a₀))
          (fun x _ => ((((hasDerivAt_id x).sub_const a₀).pow 2).const_mul (U / 2)).congr_deriv (by
            change U / 2 * ((2 : ℕ) * (x - a₀) ^ 1 * 1) = U * (x - a₀); push_cast; ring))
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      linarith [h]
    rw [← hftc, ← hi_lo, ← hi_hi]
    exact ⟨intervalIntegral.integral_mono_on ha ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        hgc.intervalIntegrable (fun x hx => (hsign x hx).1),
      intervalIntegral.integral_mono_on ha hgc.intervalIntegrable
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _) (fun x hx => (hsign x hx).2)⟩
  · push Not at ha
    have ha' : a ≤ a₀ := ha.le
    have hsign : ∀ x ∈ Icc a a₀, L * (a₀ - x) ≤ -deriv f x ∧ -deriv f x ≤ U * (a₀ - x) := fun x hx => by
      have hs := hstep x (by rwa [uIcc_of_ge ha'])
      have hnn : 0 ≤ a₀ - x := sub_nonneg.mpr hx.2
      rw [abs_sub_comm, abs_of_nonneg hnn] at hs
      have hdiff : ∀ t ∈ Icc x a₀, DifferentiableAt ℝ (deriv f) t := fun t ht => by
        have hc := hcd t (by rw [uIcc_of_ge ha']; exact ⟨hx.1.trans ht.1, ht.2⟩)
        exact ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
      have hneg : deriv f x ≤ 0 := by
        have h := (convex_Icc x a₀).mul_sub_le_image_sub_of_le_deriv
          (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have := hd2 t (by rw [uIcc_of_ge ha']; exact ⟨hx.1.trans ht.1.le, ht.2.le⟩)
            exact (iteratedDeriv_two f t ▸ this.1))
          x (left_mem_Icc.mpr hx.2) a₀ (right_mem_Icc.mpr hx.2) hx.2
        rw [hd0, zero_sub] at h; nlinarith
      rwa [abs_of_nonpos hneg] at hs
    have hi_lo : ∫ x in a..a₀, L * (a₀ - x) = (L / 2) * (a - a₀) ^ 2 := by
      have h : ∫ x in a..a₀, L * (a₀ - x) = -(L / 2) * (a₀ - a₀) ^ 2 - (-(L / 2) * (a₀ - a) ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => -(L / 2) * (a₀ - x) ^ 2) (f' := fun x => L * (a₀ - x))
          (fun x _ => ((((hasDerivAt_const x a₀).sub (hasDerivAt_id x)).pow 2).const_mul (-(L / 2))).congr_deriv (by
            change -(L / 2) * ((2 : ℕ) * (a₀ - x) ^ 1 * (0 - 1)) = L * (a₀ - x); push_cast; ring))
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      linarith [h]
    have hi_hi : ∫ x in a..a₀, U * (a₀ - x) = (U / 2) * (a - a₀) ^ 2 := by
      have h : ∫ x in a..a₀, U * (a₀ - x) = -(U / 2) * (a₀ - a₀) ^ 2 - (-(U / 2) * (a₀ - a) ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => -(U / 2) * (a₀ - x) ^ 2) (f' := fun x => U * (a₀ - x))
          (fun x _ => ((((hasDerivAt_const x a₀).sub (hasDerivAt_id x)).pow 2).const_mul (-(U / 2))).congr_deriv (by
            change -(U / 2) * ((2 : ℕ) * (a₀ - x) ^ 1 * (0 - 1)) = U * (a₀ - x); push_cast; ring))
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      linarith [h]
    have hneg_ftc : ∫ x in a..a₀, -deriv f x = f a - f a₀ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm, hftc]; ring
    have hgci : IntervalIntegrable (fun x => -deriv f x) MeasureTheory.volume a a₀ :=
      (hgc.neg.intervalIntegrable (a := a₀) (b := a)).symm
    rw [← hneg_ftc, ← hi_lo, ← hi_hi]
    exact ⟨intervalIntegral.integral_mono_on ha' ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        hgci (fun x hx => (hsign x hx).1),
      intervalIntegral.integral_mono_on ha' hgci
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _) (fun x hx => (hsign x hx).2)⟩

private lemma hgt_strict_mono_left {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fb.Z₀)
    (hz_sm : 2 * fb.C_a0 * (2 * fb.C_z + 1) * ‖z‖ ≤ (3 / 16) * fb.A₀) :
    StrictAntiOn (fun a => hgtRaw fb n a z) (Icc (-(fb.A₀ / 2)) (foldRaw fb n z)) ∧
    StrictMonoOn (fun a => hgtRaw fb n a z) (Icc (foldRaw fb n z) (fb.A₀ / 2)) := by
  have ⟨hf_le, hf_d0, _⟩ := foldRaw_spec fb n hz hz_sm
  have hderiv_sign : ∀ x ∈ Ioo (-fb.A₀) fb.A₀,
      (x < foldRaw fb n z → deriv (fun a => hgtRaw fb n a z) x < 0) ∧
      (foldRaw fb n z < x → 0 < deriv (fun a => hgtRaw fb n a z) x) := fun x hx => by
    have hdiff : ∀ t ∈ uIcc (foldRaw fb n z) x, DifferentiableAt ℝ (deriv (fun a => hgtRaw fb n a z)) t := fun t ht => by
      have ht_lt : |t| < fb.A₀ := by
        have hlo : -fb.A₀ < t := by
          rcases min_le_iff.mp ht.1 with h | h <;> linarith [(abs_le.mp hf_le).1, hx.1, fb.hA₀_pos]
        have hhi : t < fb.A₀ := by
          rcases le_max_iff.mp ht.2 with h | h <;> linarith [(abs_le.mp hf_le).2, hx.2, fb.hA₀_pos]
        exact abs_lt.mpr ⟨hlo, hhi⟩
      have hcd := (hgtRaw_contDiffAt fb n ht_lt hz).comp t (contDiffAt_id.prodMk (contDiffAt_const (c := z)))
      exact ((hcd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    constructor
    · intro hlt
      have h := (convex_Icc x (foldRaw fb n z)).mul_sub_le_image_sub_of_le_deriv
        (fun t ht => (hdiff t (by rwa [uIcc_of_ge hlt.le])).continuousAt.continuousWithinAt)
        (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht_lt : |t| < fb.A₀ := abs_lt.mpr ⟨by linarith [hx.1, ht.1], by linarith [(abs_le.mp hf_le).2, ht.2, fb.hA₀_pos]⟩
          exact (iteratedDeriv_two (fun a' => hgtRaw fb n a' z) t ▸ (hgtRaw_d1_d2 fb n ht_lt hz).2.1))
        x (left_mem_Icc.mpr hlt.le) (foldRaw fb n z) (right_mem_Icc.mpr hlt.le) hlt.le
      rw [hf_d0] at h; linarith
    · intro hgt
      have h := (convex_Icc (foldRaw fb n z) x).mul_sub_le_image_sub_of_le_deriv
        (fun t ht => (hdiff t (by rwa [uIcc_of_le hgt.le])).continuousAt.continuousWithinAt)
        (fun t ht => (hdiff t (by rw [interior_Icc] at ht; rw [uIcc_of_le hgt.le]; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht_lt : |t| < fb.A₀ := abs_lt.mpr ⟨by linarith [(abs_le.mp hf_le).1, ht.1, fb.hA₀_pos], by linarith [hx.2, ht.2]⟩
          exact (iteratedDeriv_two (fun a' => hgtRaw fb n a' z) t ▸ (hgtRaw_d1_d2 fb n ht_lt hz).2.1))
        (foldRaw fb n z) (left_mem_Icc.mpr hgt.le) x (right_mem_Icc.mpr hgt.le) hgt.le
      rw [hf_d0] at h; linarith
  have hcont_I : ∀ x ∈ Ioo (-fb.A₀) fb.A₀, DifferentiableAt ℝ (fun a => hgtRaw fb n a z) x := fun x hx =>
    ((hgtRaw_contDiffAt fb n (abs_lt.mpr hx) hz).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).differentiableAt (by norm_num)
  constructor
  · exact strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (hcont_I x ⟨by linarith [hx.1, fb.hA₀_pos], by linarith [hx.2, (abs_le.mp hf_le).2, fb.hA₀_pos]⟩).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv_sign x ⟨by linarith [hx.1, fb.hA₀_pos], by linarith [hx.2, (abs_le.mp hf_le).2, fb.hA₀_pos]⟩).1 hx.2)
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hcont_I x ⟨by linarith [hx.1, (abs_le.mp hf_le).1, fb.hA₀_pos], by linarith [hx.2, fb.hA₀_pos]⟩).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv_sign x ⟨by linarith [hx.1, (abs_le.mp hf_le).1, fb.hA₀_pos], by linarith [hx.2, fb.hA₀_pos]⟩).2 hx.1)

def lowRaw {p : Model} (fb : FoldBoundsData p) (n : ℕ) (A_c : ℝ) (v : X) : ℝ :=
  if h : ∃ a ∈ Icc (-A_c) (foldRaw fb n (Q v)), hgtRaw fb n a (Q v) = avg v
  then Classical.choose h
  else foldRaw fb n (Q v)

structure FoldChartParams (p : Model) where
  fb : FoldBoundsData p
  A_c : ℝ
  V_c : ℝ
  Z_c : ℝ
  hA_pos : 0 < A_c
  hV_pos : 0 < V_c
  hZ_pos : 0 < Z_c
  hA_eq : A_c = fb.A₀ / 2
  hV_eq : V_c = fb.V₀ / 2
  hZ_le_Z0 : Z_c ≤ fb.Z₀
  hZ_le_V : Z_c ≤ V_c / 4
  hZ_fold : 2 * fb.C_a0 * (2 * fb.C_z + 1) * Z_c < (3 / 16) * fb.A₀

def buildFoldChartParams {p : Model} (fb : FoldBoundsData p) : FoldChartParams p :=
  let A_c := fb.A₀ / 2
  let V_c := fb.V₀ / 2
  let C_h0 := 2 * fb.C_a0 * (2 * fb.C_z + 1)
  let Z_c := min fb.Z₀ (min (V_c / 4) ((3 / 32) * fb.A₀ / C_h0))
  have hCh0 : 0 < C_h0 := by have := fb.hC_a0_pos; have := fb.hC_z_pos; positivity
  { fb := fb, A_c := A_c, V_c := V_c, Z_c := Z_c
    hA_pos := by dsimp only [A_c]; linarith [fb.hA₀_pos]
    hV_pos := by dsimp only [V_c]; linarith [fb.hV₀_pos]
    hZ_pos := lt_min fb.hZ₀_pos (lt_min (by dsimp only [V_c]; linarith [fb.hV₀_pos]) (by have := fb.hA₀_pos; positivity))
    hA_eq := rfl
    hV_eq := rfl
    hZ_le_Z0 := min_le_left _ _
    hZ_le_V := (min_le_right _ _).trans (min_le_left _ _)
    hZ_fold := by
      have hz : Z_c ≤ (3 / 32) * fb.A₀ / C_h0 := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : C_h0 * Z_c ≤ (3 / 32) * fb.A₀ := (le_div_iff₀' hCh0).mp hz
      dsimp only [C_h0] at h1; linarith [fb.hA₀_pos] }

def buildChart {p : Model} (fc : FoldChartParams p) (n : ℕ) : Chart :=
  { A := fc.A_c
    V := fc.V_c
    Z := fc.Z_c
    fluct := graphFluct p fc.fb.hL fc.fb.gp n
    hgt := hgtRaw fc.fb n
    fold := foldRaw fc.fb n
    low := lowRaw fc.fb n fc.A_c }

private lemma fc_z_sm {p : Model} (fc : FoldChartParams p) {z : X} (hz : ‖z‖ < fc.Z_c) :
    2 * fc.fb.C_a0 * (2 * fc.fb.C_z + 1) * ‖z‖ < (3 / 16) * fc.fb.A₀ := by
  have hpos : 0 < 2 * fc.fb.C_a0 * (2 * fc.fb.C_z + 1) := by
    have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  exact (mul_lt_mul_of_pos_left hz hpos).trans_le fc.hZ_fold.le

private lemma fc_quad_hgt {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| ≤ fc.A_c) (hz : ‖z‖ < fc.Z_c) :
    let a₀ := foldRaw fc.fb n z
    (5 / 12) * (a - a₀) ^ 2 ≤ hgtRaw fc.fb n a z - hgtRaw fc.fb n a₀ z ∧
    hgtRaw fc.fb n a z - hgtRaw fc.fb n a₀ z ≤ (11 / 4) * (a - a₀) ^ 2 := by
  have hz0 : ‖z‖ < fc.fb.Z₀ := lt_of_lt_of_le hz fc.hZ_le_Z0
  have hsm := fc_z_sm fc hz
  have ⟨hf_le, hf_d0, _⟩ := foldRaw_spec fc.fb n hz0 hsm.le
  have hmem : ∀ x ∈ uIcc (foldRaw fc.fb n z) a, |x| < fc.fb.A₀ := fun x hx => by
    have hlo : -fc.fb.A₀ < x := by
      rcases min_le_iff.mp hx.1 with h | h <;> linarith [(abs_le.mp hf_le).1, (abs_le.mp ha).1, fc.hA_eq, fc.fb.hA₀_pos]
    have hhi : x < fc.fb.A₀ := by
      rcases le_max_iff.mp hx.2 with h | h <;> linarith [(abs_le.mp hf_le).2, (abs_le.mp ha).2, fc.hA_eq, fc.fb.hA₀_pos]
    exact abs_lt.mpr ⟨hlo, hhi⟩
  have h := strict_convex_quad (f := fun x => hgtRaw fc.fb n x z) (L := 5 / 6) (U := 11 / 2) (by norm_num) (by norm_num)
    (fun x hx => ((hgtRaw_contDiffAt fc.fb n (hmem x hx) hz0).comp x (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).of_le (by norm_num))
    hf_d0
    (fun x hx => (hgtRaw_d1_d2 fc.fb n (hmem x hx) hz0).2)
  simpa only [show (5 / 6 : ℝ) / 2 = 5 / 12 by norm_num, show (11 / 2 : ℝ) / 2 = 11 / 4 by norm_num] using h

theorem chartOK_buildChart {p : Model} (fc : FoldChartParams p) (n : ℕ) {B : Box}
    (hρ : max B.ρ (2 * Real.sqrt B.b) < fc.A_c) (hb : B.b < fc.V_c) :
    chartOK p n (buildChart fc n) B := by
  let g := buildChart fc n
  refine ⟨hρ, hb, fc.hZ_pos, foldRaw_zero fc.fb n, hgtRaw_zero fc.fb n, ?_, ?_⟩
  · intro z _hzp hz0 hzn
    change ‖z‖ < fc.Z_c at hzn
    have hzZ : ‖z‖ < fc.fb.Z₀ := lt_of_lt_of_le hzn fc.hZ_le_Z0
    have hsm := fc_z_sm fc hzn
    have ⟨hf_le, hf_d0, _⟩ := foldRaw_spec fc.fb n hzZ hsm.le
    refine ⟨by change |foldRaw fc.fb n z| < fc.A_c; linarith [fc.fb.hA₀_pos, fc.hA_eq, (abs_le.mp hf_le).1, (abs_le.mp hf_le).2],
      hf_d0, (foldRaw_contDiffAt fc.fb n hzZ hsm).of_le (by norm_num), ?_⟩
    intro a ha
    change |a| < fc.A_c at ha
    have ha0 : |a| < fc.fb.A₀ := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
    have hhq := hgtRaw_abs_le_quarter fc.fb n ha0 hzZ
    have hvn : ‖flat (hgtRaw fc.fb n a z) + z‖ < fc.V_c := by
      have : ‖flat (hgtRaw fc.fb n a z) + z‖ ≤ |hgtRaw fc.fb n a z| + ‖z‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_flat])
      have hZ_lt : ‖z‖ < fc.V_c / 4 := lt_of_lt_of_le hzn fc.hZ_le_V
      linarith [fc.hV_eq, fc.fb.hV₀_pos]
    have hQeq : Q (flat (hgtRaw fc.fb n a z) + z) = z := by
      ext j; simp only [Q, lp.coeFn_sub, Pi.sub_apply, flat_apply, avg, lp.coeFn_add, Pi.add_apply]
      by_cases hj : j = 0
      · subst hj; simp [show z 0 = 0 from hz0]
      · simp [hj]
    have hvp : proj n (flat (hgtRaw fc.fb n a z) + z) = flat (hgtRaw fc.fb n a z) + z := by
      ext j; simp only [proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
      by_cases h : n = 0 ∨ j < n
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
        have hz_j : z j = 0 := by rw [← _hzp, proj_apply, ite_eq_right h]
        simp [hj0, hz_j]
    have hins : inside n g (flat (hgtRaw fc.fb n a z) + z) := ⟨hvp, hvn, by rwa [hQeq]⟩
    have hsp : speed p n g a (flat (hgtRaw fc.fb n a z) + z) = 0 := by
      have hVlt : ‖flat (hgtRaw fc.fb n a z) + z‖ < fc.fb.gp.V_g := by
        linarith [fc.hV_eq, fc.fb.hV₀_le, fc.fb.gp.hV_pos]
      have hres := (hgtRaw_spec fc.fb n ha0 hzZ).2.1
      rw [Q_eq_self_of_avg_zero hz0] at hres
      exact (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
        (lt_of_lt_of_le ha0 fc.fb.hA₀_le) hVlt).mpr hres
    refine ⟨hins, hsp, (hgtRaw_contDiffAt fc.fb n ha0 hzZ).of_le (by norm_num),
      by change 0 < iteratedDeriv 2 (fun b => hgtRaw fc.fb n b z) a; linarith [(hgtRaw_d1_d2 fc.fb n ha0 hzZ).2.1], ?_⟩
    intro hne
    change a ≠ foldRaw fc.fb n z at hne
    have hq := (fc_quad_hgt fc n ha.le hzn).1
    have hpos : 0 < (a - foldRaw fc.fb n z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    change hgtRaw fc.fb n (foldRaw fc.fb n z) z < hgtRaw fc.fb n a z
    linarith
  · intro v hv a ha
    change |a| < fc.A_c at ha
    have hvV : ‖v‖ < fc.V_c := hv.2.1
    have hvZ : ‖Q v‖ < fc.Z_c := hv.2.2
    have ha0 : |a| < fc.fb.A₀ := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
    have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
    have hVlt : ‖v‖ < fc.fb.gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
    have hinv := invariantAt_of_fluct_eq fc.fb.hL fc.fb.gp n g rfl
      (lt_of_lt_of_le ha0 fc.fb.hA₀_le) hVlt
    refine ⟨hinv, ?_, (fc.fb.hspeed_dv n g rfl a v ha0 hv0).2.trans_lt (by norm_num)⟩
    rw [speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
      (lt_of_lt_of_le ha0 fc.fb.hA₀_le) hVlt]
    constructor
    · intro hres
      have hdecomp : v = flat (avg v) + Q v := by simp [Q]
      have hQlt : ‖Q v‖ < fc.fb.Z₀ := lt_of_lt_of_le hvZ fc.hZ_le_Z0
      have hv_le : |avg v| ≤ fc.fb.V₀ / 2 := by
        have h1 : |avg v| ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v 0
        linarith [hvV, fc.hV_eq]
      exact (hgtRaw_spec fc.fb n ha0 hQlt).2.2 (avg v) hv_le
        (by rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero v), ← hdecomp]; exact hres)
    · intro havg
      have hQlt : ‖Q v‖ < fc.fb.Z₀ := lt_of_lt_of_le hvZ fc.hZ_le_Z0
      have hres := (hgtRaw_spec fc.fb n ha0 hQlt).2.1
      rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero v)] at hres
      have hdecomp : flat (hgtRaw fc.fb n a (Q v)) + Q v = v := by
        change flat (g.hgt a (Q v)) + Q v = v; rw [← havg]; simp [Q]
      rwa [hdecomp] at hres

/-! ### 5. Lower branch, uniqueness, Hölder/Lipschitz bounds, and envelope theorem -/

theorem hgt_min_lipschitz {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z₁ z₂ : X} (hz₁ : ‖z₁‖ < fc.Z_c) (hz₂ : ‖z₂‖ < fc.Z_c) :
    |(buildChart fc n).hgt ((buildChart fc n).fold z₁) z₁ -
      (buildChart fc n).hgt ((buildChart fc n).fold z₂) z₂| ≤ 2 * fc.fb.C_z * ‖z₁ - z₂‖ := by
  have h1Z : ‖z₁‖ < fc.fb.Z₀ := lt_of_lt_of_le hz₁ fc.hZ_le_Z0
  have h2Z : ‖z₂‖ < fc.fb.Z₀ := lt_of_lt_of_le hz₂ fc.hZ_le_Z0
  have h1f := (foldRaw_spec fc.fb n h1Z (fc_z_sm fc hz₁).le).1
  have h2f := (foldRaw_spec fc.fb n h2Z (fc_z_sm fc hz₂).le).1
  have h1a : |foldRaw fc.fb n z₁| ≤ fc.A_c := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
  have h2a : |foldRaw fc.fb n z₂| ≤ fc.A_c := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
  have hmin1 := (fc_quad_hgt fc n h2a hz₁).1
  have hmin2 := (fc_quad_hgt fc n h1a hz₂).1
  have hl1 := hgtRaw_lip_z fc.fb n (a := foldRaw fc.fb n z₂) (by linarith [h2f, fc.fb.hA₀_pos]) h1Z h2Z
  have hl2 := hgtRaw_lip_z fc.fb n (a := foldRaw fc.fb n z₁) (by linarith [h1f, fc.fb.hA₀_pos]) h2Z h1Z
  change |hgtRaw fc.fb n (foldRaw fc.fb n z₁) z₁ - hgtRaw fc.fb n (foldRaw fc.fb n z₂) z₂| ≤ _
  rw [abs_le]; constructor
  · have := sq_nonneg (foldRaw fc.fb n z₁ - foldRaw fc.fb n z₂)
    rw [abs_le] at hl2; rw [norm_sub_rev] at hl2; linarith [hmin2, hl2.1, hl2.2]
  · have := sq_nonneg (foldRaw fc.fb n z₂ - foldRaw fc.fb n z₁)
    rw [abs_le] at hl1; linarith [hmin1, hl1.1, hl1.2]

theorem hgt_min_contDiffAt {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fc.Z_c) :
    ContDiffAt ℝ 4 (fun z' => (buildChart fc n).hgt ((buildChart fc n).fold z') z') z := by
  have hzZ : ‖z‖ < fc.fb.Z₀ := lt_of_lt_of_le hz fc.hZ_le_Z0
  have hsm := fc_z_sm fc hz
  have hf_le := (foldRaw_spec fc.fb n hzZ hsm.le).1
  have h1 : ContDiffAt ℝ 4 (fun q : ℝ × X => hgtRaw fc.fb n q.1 q.2) (foldRaw fc.fb n z, z) :=
    (hgtRaw_contDiffAt fc.fb n (by linarith [hf_le, fc.fb.hA₀_pos]) hzZ).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)
  have h2 : ContDiffAt ℝ 4 (fun z' : X => (foldRaw fc.fb n z', z')) z :=
    (foldRaw_contDiffAt fc.fb n hzZ hsm).prodMk contDiffAt_id
  exact ContDiffAt.comp (g := fun q : ℝ × X => hgtRaw fc.fb n q.1 q.2) (f := fun z' : X => (foldRaw fc.fb n z', z')) z h1 h2

private lemma contDiffAt_speed_five {p : Model} (fb : FoldBoundsData p) (n : ℕ)
    (g : Chart) (hg : g.fluct = graphFluct p fb.hL fb.gp n)
    {a : ℝ} {v : X} (ha : |a| < fb.A₀) (hv : ‖v‖ < fb.V₀) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) := by
  have hv_le : ‖v‖ < fb.gp.V_g := lt_of_lt_of_le hv fb.hV₀_le
  have hv_R : ‖v‖ < fb.gp.R_g := lt_of_lt_of_le hv_le fb.gp.hV_le_R
  have hU_eq : (fun q : ℝ × X => g.U q.1 q.2) = fun q : ℝ × X => graphU p fb.hL fb.gp n q.1 q.2 :=
    funext fun q => by simp [Chart.U, graphU, hg]
  have hU_cd : ContDiffAt ℝ 5 (fun q : ℝ × X => g.U q.1 q.2) (a, v) :=
    hU_eq ▸ contDiffAt_graphU_five fb.hL fb.gp n a hv_R
  have hs : safe p 0 (g.U a v) v :=
    (invariantAt_of_fluct_eq fb.hL fb.gp n g hg (lt_of_lt_of_le ha fb.hA₀_le) hv_le).2.2.2.1
  have hF_cd : ContDiffAt ℝ 5 (fun w : X × X => F p n 0 w.1 w.2) (g.U a v, v) :=
    ContDiffAt.comp (g := fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2)
      (f := fun w : X × X => ((0 : ℝ), w)) (g.U a v, v)
      ((contDiffAt_F fb.hL n hs).of_le (by norm_num : (5 : WithTop ℕ∞) ≤ ∞))
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
  have hcomp : ContDiffAt ℝ 5 (fun q : ℝ × X => F p n 0 (g.U q.1 q.2) q.2) (a, v) :=
    ContDiffAt.comp (g := fun w : X × X => F p n 0 w.1 w.2)
      (f := fun q : ℝ × X => (g.U q.1 q.2, q.2)) (a, v) hF_cd (hU_cd.prodMk contDiffAt_snd)
  exact (avgCLM.contDiff.contDiffAt.of_le le_top).comp (a, v) hcomp

theorem speed_deriv_a_eq {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < fc.A_c) (hv : inside n (buildChart fc n) v)
    (hsp : speed p n (buildChart fc n) a v = 0) :
    deriv (fun a' => speed p n (buildChart fc n) a' v) a =
      -fderiv ℝ (speed p n (buildChart fc n) a) v (flat 1) *
        deriv (fun a' => (buildChart fc n).hgt a' (Q v)) a := by
  let g := buildChart fc n
  have hvV : ‖v‖ < fc.V_c := hv.2.1
  have hvZ : ‖Q v‖ < fc.Z_c := hv.2.2
  have ha0 : |a| < fc.fb.A₀ := by linarith [fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hQlt : ‖Q v‖ < fc.fb.Z₀ := lt_of_lt_of_le hvZ fc.hZ_le_Z0
  have hVlt : ‖v‖ < fc.fb.gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have havg : avg v = g.hgt a (Q v) := by
    have hres := (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
      (lt_of_lt_of_le ha0 fc.fb.hA₀_le) hVlt).mp hsp
    have hdecomp : v = flat (avg v) + Q v := by simp [Q]
    have hv_le : |avg v| ≤ fc.fb.V₀ / 2 := by
      have h1 : |avg v| ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v 0
      linarith [hvV, fc.hV_eq]
    exact (hgtRaw_spec fc.fb n ha0 hQlt).2.2 (avg v) hv_le
      (by rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero v), ← hdecomp]; exact hres)
  have hdecomp : flat (avg v) + Q v = v := by simp [Q]
  have hsp_cd : ContDiffAt ℝ 2 (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) :=
    (contDiffAt_speed_five fc.fb n g rfl ha0 hv0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
  have hlin_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (q.1, flatCLM q.2 + Q v)) (a, avg v) :=
    contDiffAt_fst.prodMk (((flatCLM.contDiff.contDiffAt.of_le le_top).comp _ contDiffAt_snd).add contDiffAt_const)
  have hpt_eq : (a, flatCLM (avg v) + Q v) = (a, v) := by rw [flatCLM_apply, hdecomp]
  have hres_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => speed p n g q.1 (flat q.2 + Q v)) (a, avg v) := by
    have hc := ContDiffAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2)
      (f := fun q : ℝ × ℝ => (q.1, flatCLM q.2 + Q v)) (a, avg v) (hpt_eq.symm ▸ hsp_cd) hlin_cd
    have heq : (fun q : ℝ × ℝ => speed p n g q.1 (flatCLM q.2 + Q v)) =
        fun q : ℝ × ℝ => speed p n g q.1 (flat q.2 + Q v) := funext fun q => by rw [flatCLM_apply]
    exact heq ▸ hc
  have hgt_cd : ContDiffAt ℝ 2 (fun a' => g.hgt a' (Q v)) a :=
    ((hgtRaw_contDiffAt fc.fb n ha0 hQlt).comp a (contDiffAt_id.prodMk (contDiffAt_const (c := Q v)))).of_le (by norm_num)
  have hzero : ∀ᶠ a' in 𝓝 a, speed p n g a' (flat (g.hgt a' (Q v)) + Q v) = 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha0)] with a' ha'
    have hhq := hgtRaw_abs_le_quarter fc.fb n ha' hQlt
    have hvn : ‖flat (g.hgt a' (Q v)) + Q v‖ < fc.fb.gp.V_g := by
      have h1 : ‖flat (hgtRaw fc.fb n a' (Q v)) + Q v‖ ≤ |hgtRaw fc.fb n a' (Q v)| + ‖Q v‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_flat])
      have h2 : ‖Q v‖ < fc.fb.V₀ / 8 := by linarith [hvZ, fc.hZ_le_V, fc.hV_eq]
      change ‖flat (hgtRaw fc.fb n a' (Q v)) + Q v‖ < fc.fb.gp.V_g
      linarith [fc.fb.hV₀_le, fc.fb.hV₀_pos]
    have hres := (hgtRaw_spec fc.fb n ha' hQlt).2.1
    rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero v)] at hres
    exact (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
      (lt_of_lt_of_le ha' fc.fb.hA₀_le) hvn).mpr hres
  have hdv_eq : deriv (fun b => speed p n g a (flat b + Q v)) (avg v) =
      fderiv ℝ (speed p n g a) v (flat 1) := by
    have hline : HasDerivAt (fun b : ℝ => flatCLM b + Q v) (flat 1) (avg v) :=
      (flatCLM.hasFDerivAt.comp_hasDerivAt (avg v) (hasDerivAt_id (avg v))).add_const (Q v)
    have hline' : HasDerivAt (fun b : ℝ => flat b + Q v) (flat 1) (avg v) := by
      have heq : (fun b : ℝ => flatCLM b + Q v) = fun b : ℝ => flat b + Q v :=
        funext fun b => by rw [flatCLM_apply]
      exact heq ▸ hline
    have hspd : DifferentiableAt ℝ (speed p n g a) v :=
      (hsp_cd.comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    have hspd' : HasFDerivAt (speed p n g a) (fderiv ℝ (speed p n g a) v) (flat (avg v) + Q v) :=
      hdecomp.symm ▸ hspd.hasFDerivAt
    exact (hspd'.comp_hasDerivAt (avg v) hline').deriv
  have hdv_neg : fderiv ℝ (speed p n g a) v (flat 1) < 0 :=
    (fc.fb.hspeed_dv n g rfl a v ha0 hv0).2.trans_lt (by norm_num)
  have hrb_ne : deriv (fun b => speed p n g a (flat b + Q v)) (g.hgt a (Q v)) ≠ 0 := by
    rw [← havg, hdv_eq]; exact hdv_neg.ne
  have hh1 := (implicit_1d_d1_d2 (r := fun a' b => speed p n g a' (flat b + Q v))
    (h := fun a' => g.hgt a' (Q v)) (havg ▸ hres_cd) hgt_cd hzero hrb_ne).1
  rw [← havg, hdv_eq, hdecomp] at hh1
  field_simp [hdv_neg.ne] at hh1 ⊢; linarith

theorem branch_buildChart {p : Model} (fc : FoldChartParams p) (n : ℕ) :
    branch p n (buildChart fc n) := by
  let g := buildChart fc n
  intro v hv a ha ha_le hsp
  have ha_lt : |a| < fc.A_c := ha
  have hvV : ‖v‖ < fc.V_c := hv.2.1
  have hvZ : ‖Q v‖ < fc.Z_c := hv.2.2
  have ha_le' : a ≤ foldRaw fc.fb n (Q v) := ha_le
  have ha0 : |a| < fc.fb.A₀ := by linarith [ha_lt, fc.hA_eq, fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < fc.fb.V₀ := by linarith [hvV, fc.hV_eq, fc.fb.hV₀_pos]
  have hQlt : ‖Q v‖ < fc.fb.Z₀ := lt_of_lt_of_le hvZ fc.hZ_le_Z0
  have hVlt : ‖v‖ < fc.fb.gp.V_g := lt_of_lt_of_le hv0 fc.fb.hV₀_le
  have havg : avg v = g.hgt a (Q v) := by
    have hres := (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
      (lt_of_lt_of_le ha0 fc.fb.hA₀_le) hVlt).mp hsp
    have hdecomp : v = flat (avg v) + Q v := by simp [Q]
    have hv_le : |avg v| ≤ fc.fb.V₀ / 2 := by
      have h1 : |avg v| ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v 0
      linarith [hvV, fc.hV_eq]
    exact (hgtRaw_spec fc.fb n ha0 hQlt).2.2 (avg v) hv_le
      (by rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero v), ← hdecomp]; exact hres)
  have hmono := (hgt_strict_mono_left fc.fb n hQlt (fc_z_sm fc hvZ).le).1
  have hlow_eq : g.low v = a := by
    have hex : ∃ a' ∈ Icc (-fc.A_c) (foldRaw fc.fb n (Q v)), hgtRaw fc.fb n a' (Q v) = avg v :=
      ⟨a, ⟨by linarith [(abs_lt.mp ha_lt).1], ha_le'⟩, havg.symm⟩
    have hc := Classical.choose_spec hex
    have hlow_def : g.low v = Classical.choose hex := by
      change (if h : _ then Classical.choose h else _) = _; rw [dite_eq_left hex]
    rw [hlow_def]
    exact hmono.injOn ⟨by linarith [hc.1.1, fc.hA_eq], hc.1.2⟩
      ⟨by linarith [(abs_lt.mp ha_lt).1, fc.hA_eq], ha_le'⟩ (hc.2.trans havg)
  refine ⟨hlow_eq, hv, by rwa [hlow_eq], by rwa [hlow_eq], by rwa [hlow_eq], ?_, ?_, ?_⟩
  · change 0 ≤ avg v - hgtRaw fc.fb n (foldRaw fc.fb n (Q v)) (Q v)
    rw [show avg v = hgtRaw fc.fb n a (Q v) from havg]
    linarith [(fc_quad_hgt fc n ha_lt.le hvZ).1, sq_nonneg (a - foldRaw fc.fb n (Q v))]
  · intro hh0
    change avg v - hgtRaw fc.fb n (foldRaw fc.fb n (Q v)) (Q v) = 0 at hh0
    rw [show avg v = hgtRaw fc.fb n a (Q v) from havg] at hh0
    have hq := (fc_quad_hgt fc n ha_lt.le hvZ).1
    rw [hlow_eq]; have : (a - foldRaw fc.fb n (Q v)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro hhp
    change 0 < avg v - g.hgt (foldRaw fc.fb n (Q v)) (Q v) at hhp
    have halt : a < foldRaw fc.fb n (Q v) := by
      refine lt_of_le_of_ne ha_le' ?_; intro heq; rw [havg, heq, sub_self] at hhp; linarith
    have hda_neg : deriv (fun a' => speed p n g a' v) a < 0 := by
      rw [speed_deriv_a_eq fc n ha_lt hv hsp]
      have hdv_neg : fderiv ℝ (speed p n g a) v (flat 1) < 0 :=
        (fc.fb.hspeed_dv n g rfl a v ha0 hv0).2.trans_lt (by norm_num)
      have hhda_neg : deriv (fun a' => g.hgt a' (Q v)) a < 0 := by
        have hsm := fc_z_sm fc hvZ
        have ⟨hf_le, hf_d0, _⟩ := foldRaw_spec fc.fb n hQlt hsm.le
        have hdiff : ∀ t ∈ Icc a (foldRaw fc.fb n (Q v)), DifferentiableAt ℝ (deriv (fun a' => g.hgt a' (Q v))) t := fun t ht => by
          have ht_lt : |t| < fc.fb.A₀ := abs_lt.mpr
            ⟨by linarith [(abs_lt.mp ha_lt).1, ht.1, fc.hA_eq, fc.fb.hA₀_pos],
             by linarith [(abs_le.mp hf_le).2, ht.2, fc.fb.hA₀_pos]⟩
          have hcd := (hgtRaw_contDiffAt fc.fb n ht_lt hQlt).comp t (contDiffAt_id.prodMk (contDiffAt_const (c := Q v)))
          exact ((hcd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
        have h := (convex_Icc a (foldRaw fc.fb n (Q v))).mul_sub_le_image_sub_of_le_deriv
          (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hdiff t (by rw [interior_Icc] at ht; exact Ioo_subset_Icc_self ht)).differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have ht_lt : |t| < fc.fb.A₀ := abs_lt.mpr
              ⟨by linarith [(abs_lt.mp ha_lt).1, ht.1, fc.hA_eq, fc.fb.hA₀_pos],
               by linarith [(abs_le.mp hf_le).2, ht.2, fc.fb.hA₀_pos]⟩
            exact (iteratedDeriv_two (fun a' => g.hgt a' (Q v)) t ▸ (hgtRaw_d1_d2 fc.fb n ht_lt hQlt).2.1))
          a (left_mem_Icc.mpr halt.le) (foldRaw fc.fb n (Q v)) (right_mem_Icc.mpr halt.le) halt.le
        change deriv (fun a' => hgtRaw fc.fb n a' (Q v)) (foldRaw fc.fb n (Q v)) = 0 at hf_d0
        change 5 / 6 * _ ≤ deriv (fun a' => hgtRaw fc.fb n a' (Q v)) _ - deriv (fun a' => hgtRaw fc.fb n a' (Q v)) a at h
        rw [hf_d0] at h
        change deriv (fun a' => hgtRaw fc.fb n a' (Q v)) a < 0; linarith
      nlinarith
    have hlow_cd : ContDiffAt ℝ 2 g.low v := by
      have hsp_cd : ContDiffAt ℝ 2 (fun q : X × ℝ => speed p n g q.2 q.1) (v, a) := by
        have h0 : ContDiffAt ℝ 2 (fun q : ℝ × X => speed p n g q.1 q.2) (a, v) :=
          (contDiffAt_speed_five fc.fb n g rfl ha0 hv0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
        exact ContDiffAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2)
          (f := fun q : X × ℝ => (q.2, q.1)) (v, a) h0 (contDiffAt_snd.prodMk contDiffAt_fst)
      have hQ_c : ContinuousAt Q v := by
        have heq : (Q : X → X) = QCLM := funext fun x => (QCLM_eq_Q x).symm
        exact heq ▸ QCLM.continuous.continuousAt
      have havg_c : ContinuousAt avg v := avgCLM.continuous.continuousAt
      have hbracket : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v' : X, ‖v' - v‖ < δ →
          |g.low v' - a| < ε ∧ speed p n g (g.low v') v' = 0 := fun ε hε => by
        let η := min (ε / 2) (min ((foldRaw fc.fb n (Q v) - a) / 2) ((a + fc.A_c) / 2))
        have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith [(abs_lt.mp ha_lt).1]))
        have ha_m : -fc.A_c < a - η := by
          have hle : η ≤ (a + fc.A_c) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
        have ha_p : a + η < foldRaw fc.fb n (Q v) := by
          have hle : η ≤ (foldRaw fc.fb n (Q v) - a) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
        have hfold_le := (foldRaw_spec fc.fb n hQlt (fc_z_sm fc hvZ).le).1
        have hgt_m : avg v < hgtRaw fc.fb n (a - η) (Q v) := by
          rw [havg]
          exact hmono ⟨by linarith [fc.hA_eq, fc.fb.hA₀_pos], by linarith⟩
            ⟨by linarith [(abs_lt.mp ha_lt).1, fc.hA_eq], ha_le'⟩ (by linarith)
        have hgt_p : hgtRaw fc.fb n (a + η) (Q v) < avg v := by
          rw [havg]
          exact hmono ⟨by linarith [(abs_lt.mp ha_lt).1, fc.hA_eq], ha_le'⟩
            ⟨by linarith [fc.hA_eq, fc.fb.hA₀_pos], by linarith⟩ (by linarith)
        have ha_m0 : |a - η| < fc.fb.A₀ := abs_lt.mpr
          ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_le).2, fc.fb.hA₀_pos]⟩
        have ha_p0 : |a + η| < fc.fb.A₀ := abs_lt.mpr
          ⟨by linarith [ha_m, fc.hA_eq, fc.fb.hA₀_pos], by linarith [ha_p, (abs_le.mp hfold_le).2, fc.fb.hA₀_pos]⟩
        have hpair_m : ContinuousAt (fun v' : X => (a - η, Q v')) v := continuousAt_const.prodMk hQ_c
        have hpair_p : ContinuousAt (fun v' : X => (a + η, Q v')) v := continuousAt_const.prodMk hQ_c
        have hc_m : ContinuousAt (fun v' => hgtRaw fc.fb n (a - η) (Q v') - avg v') v :=
          (ContinuousAt.comp (g := fun q : ℝ × X => hgtRaw fc.fb n q.1 q.2)
            (f := fun v' : X => (a - η, Q v'))
            (hgtRaw_contDiffAt fc.fb n ha_m0 hQlt).continuousAt hpair_m).sub havg_c
        have hc_p : ContinuousAt (fun v' => avg v' - hgtRaw fc.fb n (a + η) (Q v')) v :=
          havg_c.sub
            (ContinuousAt.comp (g := fun q : ℝ × X => hgtRaw fc.fb n q.1 q.2)
              (f := fun v' : X => (a + η, Q v'))
              (hgtRaw_contDiffAt fc.fb n ha_p0 hQlt).continuousAt hpair_p)
        have hc_f : ContinuousAt (fun v' => foldRaw fc.fb n (Q v')) v :=
          ContinuousAt.comp (g := foldRaw fc.fb n) (f := Q)
            (foldRaw_contDiffAt fc.fb n hQlt (fc_z_sm fc hvZ)).continuousAt hQ_c
        have hev_all : ∀ᶠ v' in 𝓝 v,
            ‖v'‖ < fc.V_c ∧ ‖Q v'‖ < fc.Z_c ∧ a + η < foldRaw fc.fb n (Q v') ∧
            avg v' < hgtRaw fc.fb n (a - η) (Q v') ∧ hgtRaw fc.fb n (a + η) (Q v') < avg v' := by
          refine ((continuous_norm.continuousAt.eventually (gt_mem_nhds hvV)).and
            ((continuous_norm.continuousAt.comp hQ_c).eventually (gt_mem_nhds hvZ))).and
            ((hc_f.eventually (lt_mem_nhds ha_p)).and
            ((hc_m.eventually (lt_mem_nhds (by linarith : 0 < hgtRaw fc.fb n (a - η) (Q v) - avg v))).and
            (hc_p.eventually (lt_mem_nhds (by linarith : 0 < avg v - hgtRaw fc.fb n (a + η) (Q v))))))
            |>.mono fun v' ⟨⟨h1, h2⟩, ⟨h3, ⟨h4, h5⟩⟩⟩ => ⟨h1, h2, h3, by linarith, by linarith⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
        refine ⟨δ, hδ, fun v' hv' => ?_⟩
        obtain ⟨hv'V, hv'Z, hfp', hm', hp'⟩ := hball v' (by rwa [Metric.mem_ball, dist_eq_norm])
        have hQ'lt : ‖Q v'‖ < fc.fb.Z₀ := lt_of_lt_of_le hv'Z fc.hZ_le_Z0
        have hf'le := (foldRaw_spec fc.fb n hQ'lt (fc_z_sm fc hv'Z).le).1
        have hcont_I : ContinuousOn (fun x => hgtRaw fc.fb n x (Q v')) (Icc (a - η) (a + η)) := fun x hx =>
          (ContinuousAt.comp (g := fun q : ℝ × X => hgtRaw fc.fb n q.1 q.2) (f := fun t : ℝ => (t, Q v'))
            (hgtRaw_contDiffAt fc.fb n
              (abs_lt.mpr ⟨by linarith [ha_m, hx.1, fc.hA_eq, fc.fb.hA₀_pos],
                by linarith [hx.2, hfp', (abs_le.mp hf'le).2, fc.fb.hA₀_pos]⟩)
              hQ'lt).continuousAt
            (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
        obtain ⟨a', ha'm, ha'eq⟩ := intermediate_value_Icc' (by linarith : a - η ≤ a + η) hcont_I ⟨hp'.le, hm'.le⟩
        have hmono' := (hgt_strict_mono_left fc.fb n hQ'lt (fc_z_sm fc hv'Z).le).1
        have hex' : ∃ x ∈ Icc (-fc.A_c) (foldRaw fc.fb n (Q v')), hgtRaw fc.fb n x (Q v') = avg v' :=
          ⟨a', ⟨by linarith [ha_m, ha'm.1], by linarith [ha'm.2, hfp']⟩, ha'eq⟩
        have hc' := Classical.choose_spec hex'
        have hlow' : g.low v' = a' := by
          change (if h : _ then Classical.choose h else _) = a'; rw [dite_eq_left hex']
          exact hmono'.injOn ⟨by linarith [hc'.1.1, fc.hA_eq], hc'.1.2⟩
            ⟨by linarith [ha_m, ha'm.1, fc.hA_eq], by linarith [ha'm.2, hfp']⟩ (hc'.2.trans ha'eq.symm)
        have hdiff_a : |g.low v' - a| < ε := by
          rw [hlow', abs_lt]
          have : η ≤ ε / 2 := min_le_left _ _
          constructor <;> linarith [ha'm.1, ha'm.2]
        have ha'0 : |a'| < fc.fb.A₀ := abs_lt.mpr
          ⟨by linarith [ha_m, ha'm.1, fc.hA_eq, fc.fb.hA₀_pos],
           by linarith [ha'm.2, hfp', (abs_le.mp hf'le).2, fc.fb.hA₀_pos]⟩
        have hsp' : speed p n g (g.low v') v' = 0 := by
          rw [hlow']
          dsimp only at ha'eq
          have hres' := (hgtRaw_spec fc.fb n ha'0 hQ'lt).2.1
          rw [ha'eq, Q_eq_self_of_avg_zero (avg_Q_eq_zero v'), show flat (avg v') + Q v' = v' by simp [Q]] at hres'
          exact (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
            (lt_of_lt_of_le ha'0 fc.fb.hA₀_le)
            (lt_of_lt_of_le (by linarith [hv'V, fc.hV_eq, fc.fb.hV₀_pos]) fc.fb.hV₀_le)).mpr hres'
        exact ⟨hdiff_a, hsp'⟩
      have hcont_low : ContinuousAt g.low v := by
        rw [Metric.continuousAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hbd⟩ := hbracket ε hε
        exact ⟨δ, hδ, fun v' hv' => by rw [Real.dist_eq, hlow_eq]; exact (hbd v' (by rwa [← dist_eq_norm])).1⟩
      have hzero_low : ∀ᶠ v' in 𝓝 v, speed p n g (g.low v') v' = 0 := by
        obtain ⟨δ, hδ, hbd⟩ := hbracket 1 one_pos
        exact Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun v' hv' => (hbd v' (by rwa [Metric.mem_ball, dist_eq_norm] at hv')).2⟩
      exact implicit_contDiffAt (by norm_num) (by rwa [hlow_eq]) (by simpa [hlow_eq] using hda_neg.ne) hcont_low hzero_low
    exact ⟨by rwa [hlow_eq], hlow_cd, by rwa [hlow_eq]⟩

private lemma hgt_lower_convex_diff {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a₁ a₂ : ℝ} {z : X} (ha₁ : |a₁| < fc.A_c) (_ha₂ : |a₂| < fc.A_c) (hz : ‖z‖ < fc.Z_c)
    (hle : a₁ ≤ a₂) (hfold : a₂ ≤ foldRaw fc.fb n z) :
    (5 / 12) * (a₂ - a₁) ^ 2 ≤ hgtRaw fc.fb n a₁ z - hgtRaw fc.fb n a₂ z ∧
    (5 / 6) * (foldRaw fc.fb n z - a₂) * (a₂ - a₁) ≤ hgtRaw fc.fb n a₁ z - hgtRaw fc.fb n a₂ z := by
  have hzZ : ‖z‖ < fc.fb.Z₀ := lt_of_lt_of_le hz fc.hZ_le_Z0
  have hf := foldRaw_spec fc.fb n hzZ (fc_z_sm fc hz).le
  have hmem : ∀ x ∈ Icc a₁ (foldRaw fc.fb n z), |x| < fc.fb.A₀ := fun x hx =>
    abs_lt.mpr ⟨by linarith [(abs_lt.mp ha₁).1, hx.1, fc.hA_eq, fc.fb.hA₀_pos],
      by linarith [(abs_le.mp hf.1).2, hx.2, fc.fb.hA₀_pos]⟩
  have hdiff_d : ∀ t ∈ Icc a₁ (foldRaw fc.fb n z), DifferentiableAt ℝ (deriv (fun a => hgtRaw fc.fb n a z)) t := fun t ht => by
    have hcd := (hgtRaw_contDiffAt fc.fb n (hmem t ht) hzZ).comp t (contDiffAt_id.prodMk (contDiffAt_const (c := z)))
    exact ((hcd.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hslope : ∀ x ∈ Icc a₁ a₂, (5 / 6) * (foldRaw fc.fb n z - x) ≤ -deriv (fun a => hgtRaw fc.fb n a z) x := fun x hx => by
    have h := (convex_Icc x (foldRaw fc.fb n z)).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hdiff_d t ⟨hx.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff_d t (by rw [interior_Icc] at ht; exact ⟨hx.1.trans ht.1.le, ht.2.le⟩)).differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (iteratedDeriv_two (fun a => hgtRaw fc.fb n a z) t ▸
          (hgtRaw_d1_d2 fc.fb n (hmem t ⟨hx.1.trans ht.1.le, ht.2.le⟩) hzZ).2.1))
      x (left_mem_Icc.mpr (hx.2.trans hfold)) (foldRaw fc.fb n z) (right_mem_Icc.mpr (hx.2.trans hfold)) (hx.2.trans hfold)
    rw [hf.2.1] at h; linarith
  have hfc : ∀ x ∈ uIcc a₁ a₂, HasDerivAt (fun a => hgtRaw fc.fb n a z) (deriv (fun a => hgtRaw fc.fb n a z) x) x := fun x hx => by
    rw [uIcc_of_le hle] at hx
    exact (((hgtRaw_contDiffAt fc.fb n (hmem x ⟨hx.1, hx.2.trans hfold⟩) hzZ).comp x
      (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).differentiableAt (by norm_num)).hasDerivAt
  have hgc : ContinuousOn (fun x => -deriv (fun a => hgtRaw fc.fb n a z) x) (uIcc a₁ a₂) := by
    rw [uIcc_of_le hle]; exact fun x hx => (hdiff_d x ⟨hx.1, hx.2.trans hfold⟩).continuousAt.neg.continuousWithinAt
  have hftc : ∫ x in a₁..a₂, -deriv (fun a => hgtRaw fc.fb n a z) x = hgtRaw fc.fb n a₁ z - hgtRaw fc.fb n a₂ z := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hfc
      ((by rw [uIcc_of_le hle]; exact fun x hx => (hdiff_d x ⟨hx.1, hx.2.trans hfold⟩).continuousAt.continuousWithinAt :
        ContinuousOn (deriv (fun a => hgtRaw fc.fb n a z)) (uIcc a₁ a₂)).intervalIntegrable)]
    ring
  rw [← hftc]
  constructor
  · have hi : ∫ x in a₁..a₂, (5 / 6) * (a₂ - x) = (5 / 12) * (a₂ - a₁) ^ 2 := by
      have h : ∫ x in a₁..a₂, (5 / 6) * (a₂ - x) = -(5 / 12) * (a₂ - a₂) ^ 2 - (-(5 / 12) * (a₂ - a₁) ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => -(5 / 12) * (a₂ - x) ^ 2) (f' := fun x => (5 / 6) * (a₂ - x))
          (fun x _ => ((((hasDerivAt_const x a₂).sub (hasDerivAt_id x)).pow 2).const_mul (-(5 / 12))).congr_deriv (by
            change -(5 / 12) * ((2 : ℕ) * (a₂ - x) ^ 1 * (0 - 1)) = 5 / 6 * (a₂ - x); push_cast; ring))
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      linarith [h]
    rw [← hi]
    exact intervalIntegral.integral_mono_on hle
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      hgc.intervalIntegrable (fun x hx => by have := hslope x hx; linarith)
  · have hi : ∫ _x in a₁..a₂, (5 / 6) * (foldRaw fc.fb n z - a₂) = (5 / 6) * (foldRaw fc.fb n z - a₂) * (a₂ - a₁) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hi]
    exact intervalIntegral.integral_mono_on hle intervalIntegrable_const hgc.intervalIntegrable
      (fun x hx => by have := hslope x hx; linarith [hx.2])

private lemma onLower_avg_eq_hgt {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {w : X} (hw : onLower p n (buildChart fc n) w) :
    avg w = (buildChart fc n).hgt ((buildChart fc n).low w) (Q w) := by
  let g := buildChart fc n
  have hlow_lt : |g.low w| < fc.A_c := hw.2.1
  have hv_lt : ‖w‖ < fc.V_c := hw.1.2.1
  have hQ_lt : ‖Q w‖ < fc.Z_c := hw.1.2.2
  have ha0 : |g.low w| < fc.fb.A₀ := by linarith [hlow_lt, fc.hA_eq, fc.fb.hA₀_pos]
  have hQlt : ‖Q w‖ < fc.fb.Z₀ := lt_of_lt_of_le hQ_lt fc.hZ_le_Z0
  have hres := (speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n g rfl
    (lt_of_lt_of_le ha0 fc.fb.hA₀_le)
    (lt_of_lt_of_le (by linarith [hv_lt, fc.hV_eq, fc.fb.hV₀_pos]) fc.fb.hV₀_le)).mp hw.2.2.1
  have hv_le : |avg w| ≤ fc.fb.V₀ / 2 := by
    have h : |avg w| ≤ ‖w‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) w 0
    linarith [hv_lt, fc.hV_eq]
  exact (hgtRaw_spec fc.fb n ha0 hQlt).2.2 (avg w) hv_le
    (by rw [Q_eq_self_of_avg_zero (avg_Q_eq_zero w), show flat (avg w) + Q w = w by simp [Q]]; exact hres)

private lemma onLower_hgt_diff_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {w₁ w₂ : X} (hw1 : onLower p n (buildChart fc n) w₁) (hw2 : onLower p n (buildChart fc n) w₂) :
    hgtRaw fc.fb n ((buildChart fc n).low w₁) (Q w₂) -
      hgtRaw fc.fb n ((buildChart fc n).low w₂) (Q w₂) ≤ (1 + 2 * fc.fb.C_z) * ‖w₁ - w₂‖ := by
  have h1 := onLower_avg_eq_hgt fc n hw1
  have h2 := onLower_avg_eq_hgt fc n hw2
  have havg : |avg w₁ - avg w₂| ≤ ‖w₁ - w₂‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (w₁ - w₂) 0
  have h1_lt : |(buildChart fc n).low w₁| < fc.A_c := hw1.2.1
  have hlip := hgtRaw_lip_z fc.fb n (by linarith [h1_lt, fc.hA_eq, fc.fb.hA₀_pos])
    (lt_of_lt_of_le hw2.1.2.2 fc.hZ_le_Z0) (lt_of_lt_of_le hw1.1.2.2 fc.hZ_le_Z0)
  have hQsub : ‖Q w₂ - Q w₁‖ ≤ ‖w₁ - w₂‖ := by
    rw [← QCLM_eq_Q w₂, ← QCLM_eq_Q w₁, ← map_sub, QCLM_eq_Q, norm_sub_rev]; exact norm_Q_le _
  have := mul_le_mul_of_nonneg_left hQsub (by have := fc.fb.hC_z_pos; positivity : 0 ≤ 2 * fc.fb.C_z)
  change hgtRaw fc.fb n ((buildChart fc n).low w₁) (Q w₂) - hgtRaw fc.fb n ((buildChart fc n).low w₂) (Q w₂) ≤ _
  change avg w₁ = hgtRaw fc.fb n ((buildChart fc n).low w₁) (Q w₁) at h1
  change avg w₂ = hgtRaw fc.fb n ((buildChart fc n).low w₂) (Q w₂) at h2
  linarith [h1, h2, (abs_le.mp havg).2, (abs_le.mp hlip).2]

theorem low_holder_half {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v₁ v₂ : X} (h₁ : onLower p n (buildChart fc n) v₁) (h₂ : onLower p n (buildChart fc n) v₂) :
    |(buildChart fc n).low v₁ - (buildChart fc n).low v₂| ≤
      Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * fc.fb.C_z)) * Real.sqrt ‖v₁ - v₂‖ := by
  let g := buildChart fc n
  have hstep : ∀ {w₁ w₂ : X}, onLower p n g w₁ → onLower p n g w₂ →
      g.low w₁ ≤ g.low w₂ → (g.low w₂ - g.low w₁) ^ 2 ≤ (12 / 5 : ℝ) * (1 + 2 * fc.fb.C_z) * ‖w₁ - w₂‖ :=
    fun hw1 hw2 hle => by
      have hq := (hgt_lower_convex_diff fc n hw1.2.1 hw2.2.1 hw2.1.2.2 hle hw2.2.2.2.1).1
      have hd := onLower_hgt_diff_le fc n hw1 hw2
      linarith
  have hsq : (g.low v₁ - g.low v₂) ^ 2 ≤ (12 / 5 : ℝ) * (1 + 2 * fc.fb.C_z) * ‖v₁ - v₂‖ := by
    rcases le_total (g.low v₁) (g.low v₂) with hle | hle
    · rw [← neg_sub (g.low v₂), neg_sq]; exact hstep h₁ h₂ hle
    · simpa [norm_sub_rev] using hstep h₂ h₁ hle
  rw [← Real.sqrt_mul (by have := fc.fb.hC_z_pos; positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

theorem low_lipschitz_away {p : Model} (fc : FoldChartParams p) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {v₁ v₂ : X} (h₁ : onLower p n (buildChart fc n) v₁) (h₂ : onLower p n (buildChart fc n) v₂)
    (hh₁ : ε ≤ (buildChart fc n).height v₁) (hh₂ : ε ≤ (buildChart fc n).height v₂) :
    |(buildChart fc n).low v₁ - (buildChart fc n).low v₂| ≤
      (6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * fc.fb.C_z) / Real.sqrt ε * ‖v₁ - v₂‖ := by
  let g := buildChart fc n
  have hstep : ∀ {w₁ w₂ : X}, onLower p n g w₁ → onLower p n g w₂ →
      ε ≤ g.height w₂ → g.low w₁ ≤ g.low w₂ →
      g.low w₂ - g.low w₁ ≤ (6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * fc.fb.C_z) / Real.sqrt ε * ‖w₁ - w₂‖ :=
    fun {w₁ w₂} hw1 hw2 hhw2 hle => by
      have hq_lo := (hgt_lower_convex_diff fc n hw1.2.1 hw2.2.1 hw2.1.2.2 hle hw2.2.2.2.1).2
      have hd := onLower_hgt_diff_le fc n hw1 hw2
      have havg2 := onLower_avg_eq_hgt fc n hw2
      have hht : g.height w₂ = hgtRaw fc.fb n (g.low w₂) (Q w₂) - hgtRaw fc.fb n (foldRaw fc.fb n (Q w₂)) (Q w₂) := by
        change avg w₂ - _ = _; rw [havg2]; rfl
      have hq_hi := (fc_quad_hgt fc n hw2.2.1.le hw2.1.2.2).2
      have hgap_sq : (4 / 11 : ℝ) * ε ≤ (foldRaw fc.fb n (Q w₂) - g.low w₂) ^ 2 := by
        have : (g.low w₂ - foldRaw fc.fb n (Q w₂)) ^ 2 = (foldRaw fc.fb n (Q w₂) - g.low w₂) ^ 2 := by ring
        linarith
      have hgap : Real.sqrt (4 / 11) * Real.sqrt ε ≤ foldRaw fc.fb n (Q w₂) - g.low w₂ := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 11)]
        exact (Real.sqrt_le_sqrt hgap_sq).trans_eq (Real.sqrt_sq (sub_nonneg.mpr hw2.2.2.2.1))
      have hpos_g : 0 < (5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε) := by positivity
      have hmul : (5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε) * (g.low w₂ - g.low w₁) ≤
          (1 + 2 * fc.fb.C_z) * ‖w₁ - w₂‖ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) (sub_nonneg.mpr hle)).trans
          (hq_lo.trans hd)
      have hinv : ((5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε))⁻¹ =
          (6 / 5 : ℝ) * Real.sqrt (11 / 4) / Real.sqrt ε := by
        have hs : Real.sqrt (4 / 11) * Real.sqrt (11 / 4) = 1 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 11)]; norm_num
        field_simp [(Real.sqrt_pos.mpr hε).ne']; linarith [hs]
      calc g.low w₂ - g.low w₁
          = ((5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε))⁻¹ *
              ((5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε) * (g.low w₂ - g.low w₁)) := by
            field_simp [hpos_g.ne']
        _ ≤ ((5 / 6 : ℝ) * (Real.sqrt (4 / 11) * Real.sqrt ε))⁻¹ * ((1 + 2 * fc.fb.C_z) * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_g.le)
        _ = (6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * fc.fb.C_z) / Real.sqrt ε * ‖w₁ - w₂‖ := by
            rw [hinv]; ring
  rcases le_total (g.low v₁) (g.low v₂) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep h₁ h₂ hh₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), norm_sub_rev]; exact hstep h₂ h₁ hh₁ hle

/-! ### 6. Public chart wrappers for `Fold` and `Reduced` -/

theorem contDiffAt_speed_five_chart {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {v : X} (ha : |a| < fc.fb.A₀) (hv : ‖v‖ < fc.fb.V₀) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => speed p n (buildChart fc n) q.1 q.2) (a, v) :=
  contDiffAt_speed_five fc.fb n (buildChart fc n) rfl ha hv

theorem chart_hgt_quad {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| ≤ fc.A_c) (hz : ‖z‖ < fc.Z_c) :
    let g := buildChart fc n
    (5 / 12) * (a - g.fold z) ^ 2 ≤ g.hgt a z - g.hgt (g.fold z) z ∧
    g.hgt a z - g.hgt (g.fold z) z ≤ (11 / 4) * (a - g.fold z) ^ 2 :=
  fc_quad_hgt fc n ha hz

theorem chart_hgt_d2 {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fc.A_c) (hz : ‖z‖ < fc.Z_c) :
    iteratedDeriv 2 (fun a' => (buildChart fc n).hgt a' z) a ∈ Icc (5 / 6 : ℝ) (11 / 2) :=
  (hgtRaw_d1_d2 fc.fb n (by linarith [fc.hA_eq, fc.fb.hA₀_pos]) (lt_of_lt_of_le hz fc.hZ_le_Z0)).2

theorem chart_fold_abs_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fc.Z_c) :
    |(buildChart fc n).fold z| ≤ fc.fb.A₀ / 4 :=
  (foldRaw_spec fc.fb n (lt_of_lt_of_le hz fc.hZ_le_Z0) (fc_z_sm fc hz).le).1

theorem chart_fold_norm_le {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fc.Z_c) :
    |(buildChart fc n).fold z| ≤ (8 / 3 : ℝ) * fc.fb.C_a0 * (2 * fc.fb.C_z + 1) * ‖z‖ := by
  have hzZ : ‖z‖ < fc.fb.Z₀ := lt_of_lt_of_le hz fc.hZ_le_Z0
  have ⟨hm, hl⟩ := fold_phi_spec fc.fb n hzZ (fc_z_sm fc hz).le
  have h := iftFix_norm_le (Φ := foldStep fc.fb n) (by linarith [fc.fb.hA₀_pos]) (by norm_num) (by norm_num) hm hl
  have h0 : |foldStep fc.fb n (z, 0)| ≤ (1 / 6 : ℝ) * (2 * fc.fb.C_a0 * (2 * fc.fb.C_z + 1) * ‖z‖) := by
    have hd0 := hgtRaw_da_zero_le fc.fb n hzZ
    change |0 - (1 / 6) * deriv (fun a' => hgtRaw fc.fb n a' z) 0| ≤ _
    rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    exact mul_le_mul_of_nonneg_left hd0 (by norm_num)
  rw [show (1 - (7 / 8 : ℝ))⁻¹ = 8 by norm_num] at h
  change |foldRaw fc.fb n z| ≤ _ at h
  change |foldRaw fc.fb n z| ≤ _
  linarith

theorem chart_fold_d0 {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fc.Z_c) :
    deriv (fun a' => (buildChart fc n).hgt a' z) ((buildChart fc n).fold z) = 0 :=
  (foldRaw_spec fc.fb n (lt_of_lt_of_le hz fc.hZ_le_Z0) (fc_z_sm fc hz).le).2.1

theorem chart_hgt_strictAntiOn {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {z : X} (hz : ‖z‖ < fc.Z_c) :
    StrictAntiOn (fun a => (buildChart fc n).hgt a z)
      (Icc (-fc.A_c) ((buildChart fc n).fold z)) := by
  have h := (hgt_strict_mono_left fc.fb n (lt_of_lt_of_le hz fc.hZ_le_Z0) (fc_z_sm fc hz).le).1
  rwa [← fc.hA_eq] at h

theorem chart_hgt_contDiffAt {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {a : ℝ} {z : X} (ha : |a| < fc.fb.A₀) (hz : ‖z‖ < fc.Z_c) :
    ContDiffAt ℝ 5 (fun q : ℝ × X => (buildChart fc n).hgt q.1 q.2) (a, z) :=
  hgtRaw_contDiffAt fc.fb n ha (lt_of_lt_of_le hz fc.hZ_le_Z0)

end FoldExit.Geometry
