module

public import Solution.Geometry.BanachScale

@[expose] public section

/-! # Nonlinear Banach-Scale Fixed-Point Regularity

Builds on `Solution.Geometry.BanachScale`:
- `compHistP`: parameterized weighted composition on `Hist Z × P` (open domain `univ ×ˢ U`)
- `ScaleSmoothOn`: recursive uniform `C^{m+1}` smoothness predicate
- `dzProjCLM`, `dpProjCLM`, `histPairDerivCLM`
- `contDiffOn_compHistP`: `C^m` smoothness of `compHistP α β f` when `(m + 1) * α ≤ β`
- `contDiffOn_nonlinear_scale_fix`: `C^m` regularity of nonlinear weighted-history fixed points
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff NNReal BoundedContinuousFunction

namespace FoldExit.Geometry

/-! ### Parameterized weighted composition `compHistP` -/

def compHistP {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (α β : ℝ) (f : Z × P → W) (wp : Hist Z × P) : Hist W :=
  if h : (∃ f₀ : ℝ, ∀ t : Iic (0 : ℝ), ‖Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)‖ ≤ f₀) ∧
      Continuous (fun t : Iic (0 : ℝ) => Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)) then
    histMk (fun t => Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)) h.2
      (max h.1.choose 0) (le_max_right _ _) fun t => (h.1.choose_spec t).trans (le_max_left _ _)
  else 0

theorem compHistP_apply {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α β : ℝ} {f : Z × P → W} {wp : Hist Z × P} {C : ℝ}
    (hcont : Continuous fun t : Iic (0 : ℝ) => Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2))
    (hbd : ∀ t : Iic (0 : ℝ), ‖Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)‖ ≤ C)
    (t : Iic (0 : ℝ)) :
    compHistP α β f wp t = Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2) := by
  have h : (∃ f₀ : ℝ, ∀ t : Iic (0 : ℝ), ‖Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)‖ ≤ f₀) ∧
      Continuous (fun t : Iic (0 : ℝ) => Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp.1 t, wp.2)) :=
    ⟨⟨C, hbd⟩, hcont⟩
  simp only [compHistP, dite_eq_left h, histMk_apply]

theorem compHistP_eval_U {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set P} (hU_open : IsOpen U) {f : Z × P → W} {M₀ : ℝ}
    (hf_cont : ContinuousOn f (univ ×ˢ U))
    (hf_bd : ∀ z ∈ univ ×ˢ U, ‖f z‖ ≤ M₀) (hM₀ : 0 ≤ M₀)
    {α β : ℝ} (hβ_nn : 0 ≤ β) {w : Hist Z} {p : P} (hp : p ∈ U) (t : Iic (0 : ℝ)) :
    compHistP α β f (w, p) t = Real.exp (β * t.val) • f (Real.exp (-α * t.val) • w t, p) := by
  refine compHistP_apply ?_ (C := M₀) ?_ t
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (continuous_iff_continuousAt.mpr fun s =>
        ((hf_cont _ ⟨trivial, hp⟩).continuousAt
          ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hp⟩)).comp
          (((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
            w.continuous).prodMk continuous_const).continuousAt)
  · intro s
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hf_bd _ ⟨trivial, hp⟩) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hM₀
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ_nn s.property)))

/-! ### Recursive uniform `C^{m+1}` smoothness predicate -/

def ScaleSmoothOn : ℕ → ∀ {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W], Set Z → (Z → W) → Prop
  | 0, _, _, _, _, _, _, S, f =>
    ContDiffOn ℝ 1 f S ∧ (∃ M₀ ≥ (0 : ℝ), ∀ z ∈ S, ‖f z‖ ≤ M₀) ∧
    (∃ M₁ ≥ (0 : ℝ), ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ M₁)
  | m + 1, _, _, _, _, _, _, S, f =>
    ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f S ∧
    (∃ M₀ ≥ (0 : ℝ), ∀ z ∈ S, ‖f z‖ ≤ M₀) ∧
    (∃ M₁ ≥ (0 : ℝ), ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ M₁) ∧
    (∃ M₂ ≥ (0 : ℝ), ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂) ∧
    ScaleSmoothOn m S (fderiv ℝ f)

theorem ScaleSmoothOn.of_zero_bound :
    ∀ {m : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set Z} {f : Z → W},
      ScaleSmoothOn m S f → ∃ M₀ ≥ (0 : ℝ), ∀ z ∈ S, ‖f z‖ ≤ M₀
  | 0, _, _, _, _, _, _, _, _, h => h.2.1
  | _ + 1, _, _, _, _, _, _, _, _, h => h.2.1

theorem ScaleSmoothOn.contDiffOn_one :
    ∀ {m : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set Z} {f : Z → W},
      ScaleSmoothOn m S f → ContDiffOn ℝ 1 f S
  | 0, _, _, _, _, _, _, _, _, h => h.1
  | m + 1, _, _, _, _, _, _, _, _, h => h.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))

theorem ScaleSmoothOn.fderiv_bound :
    ∀ {m : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set Z} {f : Z → W},
      ScaleSmoothOn m S f → ∃ M₁ ≥ (0 : ℝ), ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ M₁
  | 0, _, _, _, _, _, _, _, _, h => h.2.2
  | _ + 1, _, _, _, _, _, _, _, _, h => h.2.2.1

theorem ScaleSmoothOn.of_succ :
    ∀ {m : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set Z} {f : Z → W},
      ScaleSmoothOn (m + 1) S f → ScaleSmoothOn m S f
  | 0, _, _, _, _, _, _, _, _, h => ⟨h.1.of_le (by norm_num), h.2.1, h.2.2.1⟩
  | m + 1, _, _, _, _, _, _, _, _, h =>
    ⟨h.1.of_le (by exact_mod_cast Nat.le_succ (m + 2)), h.2.1, h.2.2.1, h.2.2.2.1,
      ScaleSmoothOn.of_succ h.2.2.2.2⟩

theorem scaleSmoothOn_of_contDiffOn :
    ∀ (m : ℕ) {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set Z} (_hS : IsOpen S) {f : Z → W},
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f S →
      (∀ j ≤ m + 1, ∃ M ≥ (0 : ℝ), ∀ z ∈ S, ‖iteratedFDeriv ℝ j f z‖ ≤ M) →
      ScaleSmoothOn m S f
  | 0, _, _, _, _, _, _, _, _, _, hcd, hbd => by
    obtain ⟨M₀, hM₀, h0⟩ := hbd 0 (by omega)
    obtain ⟨M₁, hM₁, h1⟩ := hbd 1 (by omega)
    exact ⟨hcd,
      ⟨M₀, hM₀, fun z hz => by simpa [norm_iteratedFDeriv_zero] using h0 z hz⟩,
      ⟨M₁, hM₁, fun z hz => by simpa [norm_iteratedFDeriv_one] using h1 z hz⟩⟩
  | m + 1, _, _, _, _, _, _, S, hS, f, hcd, hbd => by
    obtain ⟨M₀, hM₀, h0⟩ := hbd 0 (by omega)
    obtain ⟨M₁, hM₁, h1⟩ := hbd 1 (by omega)
    obtain ⟨M₂, hM₂, h2⟩ := hbd 2 (by omega)
    have hfd_cd : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) S :=
      hcd.fderiv_of_isOpen hS (by norm_cast)
    have hfd_bd : ∀ j ≤ m + 1, ∃ M ≥ (0 : ℝ), ∀ z ∈ S, ‖iteratedFDeriv ℝ j (fderiv ℝ f) z‖ ≤ M := by
      intro j hj
      obtain ⟨M, hM, hb⟩ := hbd (j + 1) (by omega)
      exact ⟨M, hM, fun z hz => by simpa [norm_iteratedFDeriv_fderiv] using hb z hz⟩
    exact ⟨hcd,
      ⟨M₀, hM₀, fun z hz => by simpa [norm_iteratedFDeriv_zero] using h0 z hz⟩,
      ⟨M₁, hM₁, fun z hz => by simpa [norm_iteratedFDeriv_one] using h1 z hz⟩,
      ⟨M₂, hM₂, fun z hz => by
        have := h2 z hz
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
        exact this⟩,
      scaleSmoothOn_of_contDiffOn m hS hfd_cd hfd_bd⟩

theorem ScaleSmoothOn.congr {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} (hS : IsOpen S) :
    ∀ {k : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g₁ g₂ : Z → B},
      (∀ z ∈ S, g₁ z = g₂ z) → ScaleSmoothOn k S g₁ → ScaleSmoothOn k S g₂
  | 0, _, _, _, g₁, g₂, heq, hg => by
    obtain ⟨hcd₁, ⟨b₀, hb₀, h0₁⟩, ⟨b₁, hb₁, h1₁⟩⟩ := hg
    refine ⟨hcd₁.congr fun z hz => (heq z hz).symm,
      ⟨b₀, hb₀, fun z hz => by rw [← heq z hz]; exact h0₁ z hz⟩,
      ⟨b₁, hb₁, fun z hz => by
        have hev : g₁ =ᶠ[𝓝 z] g₂ := Filter.eventuallyEq_of_mem (hS.mem_nhds hz) heq
        rw [← hev.fderiv_eq]; exact h1₁ z hz⟩⟩
  | k + 1, _, _, _, g₁, g₂, heq, hg => by
    obtain ⟨hcd₁, ⟨b₀, hb₀, h0₁⟩, ⟨b₁, hb₁, h1₁⟩, ⟨b₂, hb₂, h2₁⟩, hd₁⟩ := hg
    have hfdeq : ∀ z ∈ S, fderiv ℝ g₁ z = fderiv ℝ g₂ z := fun z hz =>
      (Filter.eventuallyEq_of_mem (hS.mem_nhds hz) heq).fderiv_eq
    refine ⟨hcd₁.congr fun z hz => (heq z hz).symm,
      ⟨b₀, hb₀, fun z hz => by rw [← heq z hz]; exact h0₁ z hz⟩,
      ⟨b₁, hb₁, fun z hz => by rw [← hfdeq z hz]; exact h1₁ z hz⟩,
      ⟨b₂, hb₂, fun z hz => by
        rw [← (Filter.eventuallyEq_of_mem (hS.mem_nhds hz) hfdeq).fderiv_eq]; exact h2₁ z hz⟩,
      ScaleSmoothOn.congr hS hfdeq hd₁⟩

theorem ScaleSmoothOn.comp_clm_right :
    ∀ {m : ℕ} {Z W W' : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
      {S : Set Z} (_hS : IsOpen S) (L : W →L[ℝ] W') {f : Z → W},
      ScaleSmoothOn m S f → ScaleSmoothOn m S (L ∘ f)
  | 0, _, _, _, _, _, _, _, _, _, S, hS, L, f, h => by
    obtain ⟨hcd, ⟨M₀, hM₀, h0⟩, ⟨M₁, hM₁, h1⟩⟩ := h
    have hfd : ∀ z ∈ S, fderiv ℝ (L ∘ f) z = L.comp (fderiv ℝ f z) := fun z hz =>
      (L.hasFDerivAt.comp z ((hcd.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)).hasFDerivAt).fderiv
    exact ⟨L.contDiff.comp_contDiffOn hcd,
      ⟨‖L‖ * M₀, by positivity, fun z hz => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h0 z hz) (norm_nonneg L))⟩,
      ⟨‖L‖ * M₁, by positivity, fun z hz => by
        rw [hfd z hz]; exact (ContinuousLinearMap.opNorm_comp_le L _).trans
          (mul_le_mul_of_nonneg_left (h1 z hz) (norm_nonneg L))⟩⟩
  | m + 1, Z, W, W', _, _, _, _, _, _, S, hS, L, f, h => by
    obtain ⟨hcd, ⟨M₀, hM₀, h0⟩, ⟨M₁, hM₁, h1⟩, ⟨M₂, hM₂, h2⟩, hDf⟩ := h
    have hfd_eq : ∀ z ∈ S, fderiv ℝ (L ∘ f) z = postCompCLM (P := Z) L (fderiv ℝ f z) := fun z hz =>
      (L.hasFDerivAt.comp z ((hcd.differentiableOn (by simp) z hz).differentiableAt
        (hS.mem_nhds hz)).hasFDerivAt).fderiv
    have hfd_ev : ∀ z ∈ S, fderiv ℝ (L ∘ f) =ᶠ[𝓝 z] (postCompCLM (P := Z) L) ∘ fderiv ℝ f :=
      fun z hz => eventually_of_mem (hS.mem_nhds hz) hfd_eq
    have hfd2 : ∀ z ∈ S, fderiv ℝ (fderiv ℝ (L ∘ f)) z =
        (postCompCLM (P := Z) L).comp (fderiv ℝ (fderiv ℝ f) z) := fun z hz => by
      rw [(hfd_ev z hz).fderiv_eq]
      exact ((postCompCLM (P := Z) L).hasFDerivAt.comp z
        ((hDf.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)).hasFDerivAt).fderiv
    have hsm_comp : ScaleSmoothOn m S ((postCompCLM (P := Z) L) ∘ fderiv ℝ f) :=
      ScaleSmoothOn.comp_clm_right hS (postCompCLM (P := Z) L) hDf
    exact ⟨L.contDiff.comp_contDiffOn hcd,
      ⟨‖L‖ * M₀, by positivity, fun z hz => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h0 z hz) (norm_nonneg L))⟩,
      ⟨‖L‖ * M₁, by positivity, fun z hz => by
        rw [hfd_eq z hz]; exact (ContinuousLinearMap.opNorm_comp_le L _).trans
          (mul_le_mul_of_nonneg_left (h1 z hz) (norm_nonneg L))⟩,
      ⟨‖postCompCLM (P := Z) L‖ * M₂, by positivity, fun z hz => by
        rw [hfd2 z hz]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (h2 z hz) (norm_nonneg _))⟩,
      ScaleSmoothOn.congr hS (fun z hz => (hfd_eq z hz).symm) hsm_comp⟩

/-! ### Partial-derivative projections and direct Lipschitz helpers -/

def dzProjCLM (Z P W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((Z × P) →L[ℝ] W) →L[ℝ] (Z →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun (L : (Z × P) →L[ℝ] W) => L.comp (ContinuousLinearMap.inl ℝ Z P)
      map_add' := fun (L₁ L₂ : (Z × P) →L[ℝ] W) => by ext z; simp
      map_smul' := fun r (L : (Z × P) →L[ℝ] W) => by ext z; simp }
    1 fun (L : (Z × P) →L[ℝ] W) => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le L (ContinuousLinearMap.inl ℝ Z P)).trans
        (mul_le_of_le_one_right (norm_nonneg L)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]))

theorem dzProjCLM_apply {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (Z × P) →L[ℝ] W) (z : Z) : dzProjCLM Z P W L z = L (z, 0) := rfl

theorem norm_dzProjCLM_le (Z P W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : ‖dzProjCLM Z P W‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def dpProjCLM (Z P W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((Z × P) →L[ℝ] W) →L[ℝ] (P →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun (L : (Z × P) →L[ℝ] W) => L.comp (ContinuousLinearMap.inr ℝ Z P)
      map_add' := fun (L₁ L₂ : (Z × P) →L[ℝ] W) => by ext p; simp
      map_smul' := fun r (L : (Z × P) →L[ℝ] W) => by ext p; simp }
    1 fun (L : (Z × P) →L[ℝ] W) => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le L (ContinuousLinearMap.inr ℝ Z P)).trans
        (mul_le_of_le_one_right (norm_nonneg L)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simp [Prod.norm_def]))

theorem dpProjCLM_apply {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (Z × P) →L[ℝ] W) (p : P) : dpProjCLM Z P W L p = L (0, p) := rfl

theorem norm_dpProjCLM_le (Z P W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : ‖dpProjCLM Z P W‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def histPairDerivApply {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (α : ℝ) (hα : 0 ≤ α)
    (A : Hist ((Z × P) →L[ℝ] W)) (dp : Hist Z × P) : Hist W :=
  histMk (fun t => (A t) (dp.1 t, Real.exp (α * t.val) • dp.2))
    (isBoundedBilinearMap_apply.continuous.comp
      (A.continuous.prodMk (dp.1.continuous.prodMk
        ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const))))
    (‖A‖ * ‖dp‖) (by positivity) fun t => by
      refine ((A t).le_opNorm _).trans (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t) ?_
        (norm_nonneg _) (norm_nonneg A))
      rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact max_le
        ((BoundedContinuousFunction.norm_coe_le_norm dp.1 t).trans (le_max_left _ _))
        ((mul_le_of_le_one_left (norm_nonneg dp.2)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα t.property))).trans (le_max_right _ _))

/-- Combine `A : Hist ((Z × P) →L W)` into `(Hist Z × P) →L Hist W`:
`(histPairDerivCLM Z P W α hα A dp) t = (A t) (dp.1 t, exp(α t) • dp.2)`. -/
def histPairDerivCLM (Z P W : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (α : ℝ) (hα : 0 ≤ α) :
    Hist ((Z × P) →L[ℝ] W) →L[ℝ] ((Hist Z × P) →L[ℝ] Hist W) :=
  LinearMap.mkContinuous
    { toFun := fun (A : Hist ((Z × P) →L[ℝ] W)) =>
        LinearMap.mkContinuous
          { toFun := fun (dp : Hist Z × P) => histPairDerivApply α hα A dp
            map_add' := fun (d₁ d₂ : Hist Z × P) => by
              refine BoundedContinuousFunction.ext fun t => ?_
              change (A t) (d₁.1 t + d₂.1 t, Real.exp (α * t.val) • (d₁.2 + d₂.2)) =
                (A t) (d₁.1 t, Real.exp (α * t.val) • d₁.2) + (A t) (d₂.1 t, Real.exp (α * t.val) • d₂.2)
              rw [smul_add, ← map_add]; rfl
            map_smul' := fun r (dp : Hist Z × P) => by
              refine BoundedContinuousFunction.ext fun t => ?_
              change (A t) (r • dp.1 t, Real.exp (α * t.val) • (r • dp.2)) =
                r • (A t) (dp.1 t, Real.exp (α * t.val) • dp.2)
              rw [smul_comm (Real.exp (α * t.val)) r dp.2]
              exact (A t).map_smul r (dp.1 t, Real.exp (α * t.val) • dp.2) }
          ‖A‖ fun (dp : Hist Z × P) => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            exact norm_histMk_le _ _ _ _ _
      map_add' := fun (A₁ A₂ : Hist ((Z × P) →L[ℝ] W)) => by
        refine ContinuousLinearMap.ext fun dp => BoundedContinuousFunction.ext fun t => rfl
      map_smul' := fun r (A : Hist ((Z × P) →L[ℝ] W)) => by
        refine ContinuousLinearMap.ext fun dp => BoundedContinuousFunction.ext fun t => rfl }
    1 fun (A : Hist ((Z × P) →L[ℝ] W)) => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem histPairDerivCLM_apply {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (α : ℝ) (hα : 0 ≤ α)
    (A : Hist ((Z × P) →L[ℝ] W)) (dp : Hist Z × P) (t : Iic (0 : ℝ)) :
    histPairDerivCLM Z P W α hα A dp t = (A t) (dp.1 t, Real.exp (α * t.val) • dp.2) := rfl

private lemma norm_N_sub_z_le {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set P} (hU_open : IsOpen U) {N : Z × P → W}
    (hN_cd : ContDiffOn ℝ 1 N (univ ×ˢ U)) {Lz : ℝ}
    (hN_lipz : ∀ z : Z, ∀ p ∈ U, ‖fderiv ℝ (fun z' => N (z', p)) z‖ ≤ Lz)
    {p : P} (hp : p ∈ U) (z₁ z₂ : Z) :
    ‖N (z₁, p) - N (z₂, p)‖ ≤ Lz * ‖z₁ - z₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => N (z, p))
    (fun z _ =>
      (((hN_cd.differentiableOn one_ne_zero (z, p) ⟨trivial, hp⟩).differentiableAt
        ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hp⟩)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const p))).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => hN_lipz z p hp) trivial trivial

private lemma norm_N_sub_p_le {Z P W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set P} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {N : Z × P → W}
    (hN_cd : ContDiffOn ℝ 1 N (univ ×ˢ U)) {M₁ : ℝ}
    (hDN_bd : ∀ x ∈ univ ×ˢ U, ‖fderiv ℝ N x‖ ≤ M₁)
    (z : Z) {p₁ p₂ : P} (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U) :
    ‖N (z, p₁) - N (z, p₂)‖ ≤ M₁ * ‖p₁ - p₂‖ := by
  have hm := (convex_univ.prod hU_conv).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => ((hN_cd.differentiableOn one_ne_zero x hx).differentiableAt
      ((isOpen_univ.prod hU_open).mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
    hDN_bd ⟨trivial, hp₂⟩ ⟨trivial, hp₁⟩ (x := (z, p₂)) (y := (z, p₁))
  simpa [Prod.norm_def] using hm

/-! ### Smoothness of `compHistP` -/

/-- `compHistP α β f` is `C^m` on the open set `univ ×ˢ U` in `Hist Z × P` whenever
`0 < α` and `(m + 1) * α ≤ β`. -/
theorem contDiffOn_compHistP :
    ∀ (m : ℕ) {Z P W : Type}
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      {U : Set P} (_hU_open : IsOpen U) (_hU_conv : Convex ℝ U)
      {f : Z × P → W} (_hf : ScaleSmoothOn m (univ ×ˢ U) f)
      {α β : ℝ} (_hα : 0 < α) (_hβα : ((m + 1 : ℕ) : ℝ) * α ≤ β),
      ContDiffOn ℝ m (compHistP α β f) (univ ×ˢ U) := by
  intro m
  induction m with
  | zero =>
    intro Z P W _ _ _ _ _ _ U hU_open hU_conv f hf α β hα hβα
    obtain ⟨M₀, hM₀, hf_bd⟩ := hf.of_zero_bound
    obtain ⟨M₁, hM₁, hDf_bd⟩ := hf.fderiv_bound
    have hβ_ge_α : α ≤ β := by simpa using hβα
    have hβ_nn : 0 ≤ β := by linarith
    rw [Nat.cast_zero, contDiffOn_zero]
    intro wp₀ hwp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M₁ + 1), by positivity, fun wp hwp hdist => ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hle : ‖compHistP α β f wp - compHistP α β f wp₀‖ ≤ M₁ * ‖wp - wp₀‖ := by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hM₁ (norm_nonneg _))).mpr fun t => ?_
      change ‖compHistP α β f wp t - compHistP α β f wp₀ t‖ ≤ _
      rw [compHistP_eval_U hU_open hf.contDiffOn_one.continuousOn hf_bd hM₀ hβ_nn hwp.2 t,
        compHistP_eval_U hU_open hf.contDiffOn_one.continuousOn hf_bd hM₀ hβ_nn hwp₀.2 t,
        ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hmv := (convex_univ.prod hU_conv).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => ((hf.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt
          ((isOpen_univ.prod hU_open).mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt)
        hDf_bd ⟨trivial, hwp₀.2⟩ ⟨trivial, hwp.2⟩
        (x := (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2))
        (y := (Real.exp (-α * t.val) • wp.1 t, wp.2))
      have ht_le : t.val ≤ 0 := t.property
      have he_ge1 : 1 ≤ Real.exp (-α * t.val) :=
        Real.one_le_exp (by nlinarith [hα.le, ht_le])
      have harg_le : ‖(Real.exp (-α * t.val) • wp.1 t, wp.2) -
          (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2)‖ ≤ Real.exp (-α * t.val) * ‖wp - wp₀‖ := by
        rw [Prod.mk_sub_mk, ← smul_sub, Prod.norm_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact max_le
          (mul_le_mul_of_nonneg_left
            ((BoundedContinuousFunction.norm_coe_le_norm (wp.1 - wp₀.1) t).trans (le_max_left _ _))
            (Real.exp_pos _).le)
          ((le_max_right ‖wp.1 - wp₀.1‖ ‖wp.2 - wp₀.2‖).trans
            (le_mul_of_one_le_left (norm_nonneg (wp - wp₀)) he_ge1))
      calc Real.exp (β * t.val) * ‖f _ - f _‖
          ≤ Real.exp (β * t.val) * (M₁ * (Real.exp (-α * t.val) * ‖wp - wp₀‖)) :=
            mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left harg_le hM₁)) (Real.exp_pos _).le
        _ = M₁ * (Real.exp ((β - α) * t.val) * ‖wp - wp₀‖) := by
            rw [show (β - α) * t.val = β * t.val + (-α * t.val) by ring, Real.exp_add]; ring
        _ ≤ M₁ * (1 * ‖wp - wp₀‖) := by
            gcongr
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ_ge_α) t.property)
        _ = M₁ * ‖wp - wp₀‖ := by ring
    calc ‖compHistP α β f wp - compHistP α β f wp₀‖
        ≤ M₁ * ‖wp - wp₀‖ := hle
      _ ≤ (M₁ + 1) * ‖wp - wp₀‖ := by gcongr; linarith
      _ < (M₁ + 1) * (ε / (M₁ + 1)) := by gcongr
      _ = ε := by field_simp
  | succ m ih =>
    intro Z P W _ _ _ _ _ _ U hU_open hU_conv f hf α β hα hβα
    obtain ⟨hf_cd, ⟨M₀, hM₀, hf_bd⟩, ⟨M₁, hM₁, hDf_bd⟩, ⟨M₂, hM₂, hD2_bd⟩, hDf_sm⟩ := hf
    have hβ_sub : ((m + 1 : ℕ) : ℝ) * α ≤ β - α := by
      have : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
      linarith
    have hβ_2α : 2 * α ≤ β := by
      have hm : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hβα; nlinarith
    have hβ_nn : 0 ≤ β := by linarith
    have hβα_nn : 0 ≤ β - α := by linarith
    have hDf_hist_sm : ContDiffOn ℝ m (compHistP α (β - α) (fderiv ℝ f)) (univ ×ˢ U) :=
      ih hU_open hU_conv hDf_sm hα hβ_sub
    have hL_sm : ContDiffOn ℝ m
        (fun wp => histPairDerivCLM Z P W α hα.le (compHistP α (β - α) (fderiv ℝ f) wp)) (univ ×ˢ U) :=
      (histPairDerivCLM Z P W α hα.le).contDiff.comp_contDiffOn hDf_hist_sm
    have hderiv : ∀ wp₀ ∈ (univ ×ˢ U : Set (Hist Z × P)), HasFDerivAt (compHistP α β f)
        (histPairDerivCLM Z P W α hα.le (compHistP α (β - α) (fderiv ℝ f) wp₀)) wp₀ := by
      intro wp₀ hwp₀
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hΩ_ev : ∀ᶠ h in 𝓝 (0 : Hist Z × P), wp₀ + h ∈ (univ ×ˢ U : Set (Hist Z × P)) := by
        have ht : Tendsto (fun h : Hist Z × P => wp₀ + h) (𝓝 0) (𝓝 wp₀) := by
          simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : Hist Z × P)))
        exact ht ((isOpen_univ.prod hU_open).mem_nhds hwp₀)
      filter_upwards [hΩ_ev, Metric.ball_mem_nhds (0 : Hist Z × P) (show 0 < c / (M₂ + 1) by positivity)] with h hmem hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hbd : ‖compHistP α β f (wp₀ + h) - compHistP α β f wp₀ -
          histPairDerivCLM Z P W α hα.le (compHistP α (β - α) (fderiv ℝ f) wp₀) h‖ ≤ M₂ * ‖h‖ ^ 2 := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
        change ‖compHistP α β f (wp₀ + h) t - compHistP α β f wp₀ t -
            histPairDerivCLM Z P W α hα.le (compHistP α (β - α) (fderiv ℝ f) wp₀) h t‖ ≤ _
        rw [histPairDerivCLM_apply,
          compHistP_eval_U hU_open hf_cd.continuousOn hf_bd hM₀ hβ_nn hmem.2 t,
          compHistP_eval_U hU_open hf_cd.continuousOn hf_bd hM₀ hβ_nn hwp₀.2 t,
          compHistP_eval_U hU_open hDf_sm.contDiffOn_one.continuousOn hDf_bd hM₁ hβα_nn hwp₀.2 t]
        have heq_t : Real.exp (β * t.val) • f (Real.exp (-α * t.val) • (wp₀ + h).1 t, (wp₀ + h).2) -
            Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) -
            (Real.exp ((β - α) * t.val) • fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2))
              (h.1 t, Real.exp (α * t.val) • h.2) =
            Real.exp (β * t.val) •
              (f ((Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) + (Real.exp (-α * t.val) • h.1 t, h.2)) -
               f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) -
               fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2)
                 (Real.exp (-α * t.val) • h.1 t, h.2)) := by
          have hlin : (Real.exp (-α * t.val) • h.1 t, h.2) =
              Real.exp (-α * t.val) • (h.1 t, Real.exp (α * t.val) • h.2) := by
            ext
            · rfl
            · simp [smul_smul, ← Real.exp_add]
          have harg : (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) +
              Real.exp (-α * t.val) • (h.1 t, Real.exp (α * t.val) • h.2) =
              (Real.exp (-α * t.val) • (wp₀ + h).1 t, (wp₀ + h).2) := by
            ext
            · simp [Prod.fst_add, smul_add]
            · simp [Prod.snd_add, smul_smul, ← Real.exp_add]
          have hsm : (Real.exp ((β - α) * t.val) • fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2))
              (h.1 t, Real.exp (α * t.val) • h.2) =
              Real.exp (β * t.val) • (Real.exp (-α * t.val) •
                fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) (h.1 t, Real.exp (α * t.val) • h.2)) := by
            rw [smul_apply, smul_smul, ← Real.exp_add]; congr 2; ring
          calc Real.exp (β * t.val) • f (Real.exp (-α * t.val) • (wp₀ + h).1 t, (wp₀ + h).2) -
                Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) -
                (Real.exp ((β - α) * t.val) • fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2))
                  (h.1 t, Real.exp (α * t.val) • h.2)
              = Real.exp (β * t.val) • f (Real.exp (-α * t.val) • (wp₀ + h).1 t, (wp₀ + h).2) -
                Real.exp (β * t.val) • f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) -
                Real.exp (β * t.val) • (Real.exp (-α * t.val) •
                  fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) (h.1 t, Real.exp (α * t.val) • h.2)) := by
                  rw [hsm]
            _ = Real.exp (β * t.val) •
                (f ((Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) + (Real.exp (-α * t.val) • h.1 t, h.2)) -
                 f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2) -
                 fderiv ℝ f (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2)
                   (Real.exp (-α * t.val) • h.1 t, h.2)) := by
                  rw [hlin, ← harg, map_smul, smul_sub, smul_sub]
        rw [heq_t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have htay := norm_taylor_rem_of_D2 (convex_univ.prod hU_conv) hM₂
          (fun z hz => (hf_cd.differentiableOn (by simp) z hz).differentiableAt
            ((isOpen_univ.prod hU_open).mem_nhds hz))
          (fun z hz => (hDf_sm.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt
            ((isOpen_univ.prod hU_open).mem_nhds hz))
          hD2_bd ⟨trivial, hwp₀.2⟩
          (x := (Real.exp (-α * t.val) • wp₀.1 t, wp₀.2))
          (h := (Real.exp (-α * t.val) • h.1 t, h.2))
          ⟨trivial, hmem.2⟩
        have ht_le : t.val ≤ 0 := t.property
        have he_ge1 : 1 ≤ Real.exp (-α * t.val) :=
          Real.one_le_exp (by nlinarith [hα.le, ht_le])
        have harg_le : ‖(Real.exp (-α * t.val) • h.1 t, h.2)‖ ≤ Real.exp (-α * t.val) * ‖h‖ := by
          rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact max_le
            (mul_le_mul_of_nonneg_left
              ((BoundedContinuousFunction.norm_coe_le_norm h.1 t).trans (le_max_left _ _))
              (Real.exp_pos _).le)
            ((le_max_right ‖h.1‖ ‖h.2‖).trans (le_mul_of_one_le_left (norm_nonneg h) he_ge1))
        have harg_sq : ‖(Real.exp (-α * t.val) • h.1 t, h.2)‖ ^ 2 ≤
            Real.exp ((2 : ℕ) * (-α * t.val)) * ‖h‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) harg_le 2
          rwa [mul_pow, ← Real.exp_nat_mul] at this
        calc Real.exp (β * t.val) * ‖_‖
            ≤ Real.exp (β * t.val) * (M₂ * (Real.exp ((2 : ℕ) * (-α * t.val)) * ‖h‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (htay.trans (mul_le_mul_of_nonneg_left harg_sq hM₂)) (Real.exp_pos _).le
          _ = M₂ * (Real.exp ((β - 2 * α) * t.val) * ‖h‖ ^ 2) := by
              rw [show (β - 2 * α) * t.val = β * t.val + (2 : ℕ) * (-α * t.val) by push_cast; ring,
                Real.exp_add]; ring
          _ ≤ M₂ * (1 * ‖h‖ ^ 2) := by
              gcongr
              exact Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ_2α) t.property)
          _ = M₂ * ‖h‖ ^ 2 := by ring
      calc ‖compHistP α β f (wp₀ + h) - compHistP α β f wp₀ -
              histPairDerivCLM Z P W α hα.le (compHistP α (β - α) (fderiv ℝ f) wp₀) h‖
          ≤ M₂ * ‖h‖ ^ 2 := hbd
        _ = (M₂ * ‖h‖) * ‖h‖ := by ring
        _ ≤ ((M₂ + 1) * (c / (M₂ + 1))) * ‖h‖ := by
            gcongr; nlinarith [norm_nonneg h, hball.le]
        _ = c * ‖h‖ := by field_simp
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_univ.prod hU_open)]
    refine ⟨fun wp hwp => (hderiv wp hwp).differentiableAt.differentiableWithinAt,
      by simp, hL_sm.congr fun wp hwp => (hderiv wp hwp).fderiv⟩

/-! ### Nonlinear scale fixed-point theorem -/

def nlWeight : ℕ → ℕ
  | 0 => 2
  | m + 1 => (m + 2 + (2 ^ (m + 1) - 1) * (m + 1)) * nlWeight m

theorem nlWeight_pos (m : ℕ) : 0 < nlWeight m := by
  induction m with
  | zero => norm_num [nlWeight]
  | succ m ih =>
    simp only [nlWeight]
    exact Nat.mul_pos (by omega) ih

private lemma nlScale_compat {Z W P : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU_open : IsOpen U)
    {N : Z × P → W} (hN_cd : ContDiffOn ℝ 1 N (univ ×ˢ U))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hN_bd : ∀ z ∈ univ ×ˢ U, ‖N z‖ ≤ M₀)
    {Lz : ℝ} (hLz : 0 ≤ Lz)
    (hN_lipz : ∀ z : Z, ∀ p ∈ U, ‖fderiv ℝ (fun z' => N (z', p)) z‖ ≤ Lz)
    {ηmin ηmax : ℝ} (hηmin_nn : 0 ≤ ηmin)
    (K : ∀ η, Hist W →L[ℝ] Hist Z)
    (hK_norm : ∀ η ∈ Icc ηmin ηmax, ‖K η‖ * Lz ≤ 1 / 2)
    (hK_compat : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
      (histEmbed Z h).comp (K α) = (K β).comp (histEmbed W h))
    (L₀ : P → ∀ η, Hist Z)
    (hL₀_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
      histEmbed Z h (L₀ p α) = L₀ p β)
    (u : P → ∀ η, Hist Z)
    (hu_fix : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax,
      u p η = L₀ p η + K η (compHistP η η N (u p η, p)))
    {p : P} (hp : p ∈ U) {α β : ℝ} (h : α ≤ β)
    (hα : α ∈ Icc ηmin ηmax) (hβ : β ∈ Icc ηmin ηmax) :
    histEmbed Z h (u p α) = u p β := by
  have hα0 : 0 ≤ α := hηmin_nn.trans hα.1
  have hβ0 : 0 ≤ β := hηmin_nn.trans hβ.1
  have hfx := congr_arg (histEmbed Z h) (hu_fix p hp α hα)
  rw [map_add, hL₀_compat p hp α β h hα hβ] at hfx
  have hkc := congr_arg (fun T => T (compHistP α α N (u p α, p))) (hK_compat α β h hα hβ)
  simp only [ContinuousLinearMap.comp_apply] at hkc
  rw [hkc] at hfx
  have hcm : histEmbed W h (compHistP α α N (u p α, p)) =
      compHistP β β N (histEmbed Z h (u p α), p) := by
    ext t
    rw [histEmbed_apply,
      compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hα0 hp t,
      compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hβ0 hp t,
      histEmbed_apply, smul_smul, ← Real.exp_add, smul_smul, ← Real.exp_add]
    have h1 : (β - α) * t.val + α * t.val = β * t.val := by ring
    have h2 : -β * t.val + (β - α) * t.val = -α * t.val := by ring
    rw [h1, h2]
  rw [hcm] at hfx
  have heq_sub : histEmbed Z h (u p α) - u p β =
      K β (compHistP β β N (histEmbed Z h (u p α), p) - compHistP β β N (u p β, p)) := by
    conv_lhs => rw [hfx, hu_fix p hp β hβ]
    rw [map_sub]; abel
  have hbd : ‖histEmbed Z h (u p α) - u p β‖ ≤ (1 / 2) * ‖histEmbed Z h (u p α) - u p β‖ := by
    conv_lhs => rw [heq_sub]
    have hcomp_lip : ‖compHistP β β N (histEmbed Z h (u p α), p) - compHistP β β N (u p β, p)‖ ≤
        Lz * ‖histEmbed Z h (u p α) - u p β‖ := by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hLz (norm_nonneg _))).mpr fun t => ?_
      change ‖compHistP β β N (histEmbed Z h (u p α), p) t - compHistP β β N (u p β, p) t‖ ≤ _
      rw [compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hβ0 hp t,
        compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hβ0 hp t,
        ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := norm_N_sub_z_le hU_open hN_cd hN_lipz hp
        (Real.exp (-β * t.val) • histEmbed Z h (u p α) t) (Real.exp (-β * t.val) • u p β t)
      have h1' : ‖N (Real.exp (-β * t.val) • histEmbed Z h (u p α) t, p) -
            N (Real.exp (-β * t.val) • u p β t, p)‖ ≤
          Lz * (Real.exp (-β * t.val) * ‖(histEmbed Z h (u p α) - u p β) t‖) := by
        refine h1.trans_eq ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
      calc Real.exp (β * t.val) * ‖N _ - N _‖
          ≤ Real.exp (β * t.val) * (Lz * (Real.exp (-β * t.val) * ‖(histEmbed Z h (u p α) - u p β) t‖)) :=
            mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le
        _ = Lz * ‖(histEmbed Z h (u p α) - u p β) t‖ := by
            rw [show Real.exp (β * t.val) * (Lz * (Real.exp (-β * t.val) * ‖(histEmbed Z h (u p α) - u p β) t‖)) =
              Lz * (Real.exp (β * t.val) * Real.exp (-β * t.val)) * ‖(histEmbed Z h (u p α) - u p β) t‖ by ring,
              ← Real.exp_add, show β * t.val + (-β * t.val) = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ Lz * ‖histEmbed Z h (u p α) - u p β‖ := mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.norm_coe_le_norm _ t) hLz
    have h1 := ((K β).le_opNorm _).trans (mul_le_mul_of_nonneg_left hcomp_lip (norm_nonneg _))
    have h2 : ‖K β‖ * (Lz * ‖histEmbed Z h (u p α) - u p β‖) =
        (‖K β‖ * Lz) * ‖histEmbed Z h (u p α) - u p β‖ := by ring
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right (hK_norm β hβ) (norm_nonneg (histEmbed Z h (u p α) - u p β))))
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg (histEmbed Z h (u p α) - u p β)]) (norm_nonneg _)))

private lemma nlScale_K_lip_pair {Z W P : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {N : Z × P → W} (hN_cd : ContDiffOn ℝ 1 N (univ ×ˢ U))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hN_bd : ∀ z ∈ univ ×ˢ U, ‖N z‖ ≤ M₀)
    (hDN_bd : ∀ x ∈ univ ×ˢ U, ‖fderiv ℝ N x‖ ≤ M₁)
    {Lz : ℝ} (hLz : 0 ≤ Lz)
    (hN_lipz : ∀ z : Z, ∀ p ∈ U, ‖fderiv ℝ (fun z' => N (z', p)) z‖ ≤ Lz)
    {η : ℝ} (hη0 : 0 ≤ η) (K : Hist W →L[ℝ] Hist Z) (hKLz : ‖K‖ * Lz ≤ 1 / 2)
    {w₁ w₂ : Hist Z} {p₁ p₂ : P} (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U) :
    ‖K (compHistP η η N (w₁, p₁)) - K (compHistP η η N (w₂, p₂))‖ ≤
      (1 / 2) * ‖w₁ - w₂‖ + (‖K‖ * M₁) * ‖p₁ - p₂‖ := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ N (0, p₁))).trans (hDN_bd (0, p₁) ⟨trivial, hp₁⟩)
  rw [← map_sub]
  have hcl : ‖compHistP η η N (w₁, p₁) - compHistP η η N (w₂, p₂)‖ ≤
      Lz * ‖w₁ - w₂‖ + M₁ * ‖p₁ - p₂‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
    change ‖compHistP η η N (w₁, p₁) t - compHistP η η N (w₂, p₂) t‖ ≤ _
    rw [compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hη0 hp₁ t,
      compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hη0 hp₂ t,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (N (Real.exp (-η * t.val) • w₁ t, p₁))
      (N (Real.exp (-η * t.val) • w₂ t, p₁))
      (N (Real.exp (-η * t.val) • w₂ t, p₂))
    have h1 : ‖N (Real.exp (-η * t.val) • w₁ t, p₁) - N (Real.exp (-η * t.val) • w₂ t, p₁)‖ ≤
        Lz * (Real.exp (-η * t.val) * ‖(w₁ - w₂) t‖) :=
      (norm_N_sub_z_le hU_open hN_cd hN_lipz hp₁ _ _).trans_eq
        (by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl)
    have h2 := norm_N_sub_p_le hU_open hU_conv hN_cd hDN_bd (Real.exp (-η * t.val) • w₂ t) hp₁ hp₂
    have he_le : Real.exp (η * t.val) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη0 t.property)
    have hpe : Real.exp (η * t.val) * (Lz * (Real.exp (-η * t.val) * ‖(w₁ - w₂) t‖)) =
        Lz * ‖(w₁ - w₂) t‖ := by
      rw [show Real.exp (η * t.val) * (Lz * (Real.exp (-η * t.val) * ‖(w₁ - w₂) t‖)) =
        Lz * (Real.exp (η * t.val) * Real.exp (-η * t.val)) * ‖(w₁ - w₂) t‖ by ring,
        ← Real.exp_add, show η * t.val + (-η * t.val) = 0 by ring, Real.exp_zero, mul_one]
    calc Real.exp (η * t.val) * ‖N (Real.exp (-η * t.val) • w₁ t, p₁) - N (Real.exp (-η * t.val) • w₂ t, p₂)‖
        ≤ Real.exp (η * t.val) * (Lz * (Real.exp (-η * t.val) * ‖(w₁ - w₂) t‖) + M₁ * ‖p₁ - p₂‖) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (Real.exp_pos _).le
      _ = Lz * ‖(w₁ - w₂) t‖ + Real.exp (η * t.val) * (M₁ * ‖p₁ - p₂‖) := by rw [mul_add, hpe]
      _ ≤ Lz * ‖w₁ - w₂‖ + M₁ * ‖p₁ - p₂‖ := add_le_add
          (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) t) hLz)
          (mul_le_of_le_one_left (by positivity) he_le)
  calc ‖K _‖ ≤ ‖K‖ * (Lz * ‖w₁ - w₂‖ + M₁ * ‖p₁ - p₂‖) :=
        (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hcl (norm_nonneg K))
    _ = (‖K‖ * Lz) * ‖w₁ - w₂‖ + (‖K‖ * M₁) * ‖p₁ - p₂‖ := by ring
    _ ≤ (1 / 2) * ‖w₁ - w₂‖ + (‖K‖ * M₁) * ‖p₁ - p₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hKLz (norm_nonneg _)) le_rfl

private lemma nlScale_rem_bd {Z W P : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {N : Z × P → W} (hN_cd : ContDiffOn ℝ 2 N (univ ×ˢ U))
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hN_bd : ∀ x ∈ univ ×ˢ U, ‖N x‖ ≤ M₀)
    (hdz_bd : ∀ x ∈ univ ×ˢ U, ‖(dzProjCLM Z P W ∘ fderiv ℝ N) x‖ ≤ M₁)
    (hdp_bd : ∀ x ∈ univ ×ˢ U, ‖(dpProjCLM Z P W ∘ fderiv ℝ N) x‖ ≤ M₁)
    (hD2_bd : ∀ x ∈ univ ×ˢ U, ‖fderiv ℝ (fderiv ℝ N) x‖ ≤ M₂)
    (hDN_cd : ContDiffOn ℝ 1 (fderiv ℝ N) (univ ×ˢ U))
    {η α₀ Δ C : ℝ} (hη0 : 0 ≤ η) (hα₀0 : 0 ≤ α₀) (hΔ0 : 0 ≤ Δ)
    (hΔ_le_η : Δ ≤ η) (hη_ge_2α₀ : 2 * α₀ ≤ η) (hC_nn : 0 ≤ C)
    {p₀ h : P} (hp₀ : p₀ ∈ U) (hp_h : p₀ + h ∈ U)
    {u₁ u₀ uα₁ uα₀ : Hist Z}
    (huc : ∀ t : Iic (0 : ℝ), Real.exp (-α₀ * t.val) • uα₀ t = Real.exp (-η * t.val) • u₀ t)
    (hdu_c : ∀ t : Iic (0 : ℝ),
      Real.exp (-η * t.val) • (u₁ - u₀) t = Real.exp (-α₀ * t.val) • (uα₁ - uα₀) t)
    (hα_bd : ‖uα₁ - uα₀‖ ≤ C * ‖h‖) :
    ‖compHistP η η N (u₁, p₀ + h) - compHistP η η N (u₀, p₀) -
      histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u₀, p₀)) (u₁ - u₀) -
      histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (uα₀, p₀))
        (constHistCLM P (η - Δ) (sub_nonneg.mpr hΔ_le_η) h)‖ ≤
      M₂ * (C + 1) ^ 2 * ‖h‖ ^ 2 := by
  have hdz_cont : ContinuousOn (dzProjCLM Z P W ∘ fderiv ℝ N) (univ ×ˢ U) :=
    (dzProjCLM Z P W).continuous.comp_continuousOn hDN_cd.continuousOn
  have hdp_cont : ContinuousOn (dpProjCLM Z P W ∘ fderiv ℝ N) (univ ×ˢ U) :=
    (dpProjCLM Z P W).continuous.comp_continuousOn hDN_cd.continuousOn
  have hNd : ∀ z ∈ (univ ×ˢ U : Set (Z × P)), DifferentiableAt ℝ N z := fun z hz =>
    (hN_cd.differentiableOn (by simp) z hz).differentiableAt ((isOpen_univ.prod hU_open).mem_nhds hz)
  have hDNd : ∀ z ∈ (univ ×ˢ U : Set (Z × P)), DifferentiableAt ℝ (fderiv ℝ N) z := fun z hz =>
    (hDN_cd.differentiableOn one_ne_zero z hz).differentiableAt ((isOpen_univ.prod hU_open).mem_nhds hz)
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  have he1 := compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hη0 hp_h t (α := η) (w := u₁)
  have he2 := compHistP_eval_U hU_open hN_cd.continuousOn hN_bd hM₀ hη0 hp₀ t (α := η) (w := u₀)
  have he3 := compHistP_eval_U hU_open hdz_cont hdz_bd hM₁ le_rfl hp₀ t (α := η) (w := u₀)
  have he4 := compHistP_eval_U hU_open hdp_cont hdp_bd hM₁ hΔ0 hp₀ t (α := α₀) (w := uα₀)
  set z0 : Z := Real.exp (-η * t.val) • u₀ t
  set dz : Z := Real.exp (-η * t.val) • (u₁ - u₀) t
  set x0 : Z × P := (z0, p₀)
  set dx : Z × P := (dz, h)
  have hsum_eq : x0 + dx = (Real.exp (-η * t.val) • u₁ t, p₀ + h) := by
    refine Prod.ext ?_ rfl
    change z0 + dz = Real.exp (-η * t.val) • u₁ t
    simp only [z0, dz, FunLike.coe_sub, Pi.sub_apply, ← smul_add, add_sub_cancel]
  have hlin_eq : Real.exp (η * t.val) • fderiv ℝ N x0 dx =
      (Real.exp (0 * t.val) • dzProjCLM Z P W (fderiv ℝ N x0)) ((u₁ - u₀) t) +
      (Real.exp (Δ * t.val) • dpProjCLM Z P W (fderiv ℝ N x0)) (Real.exp ((η - Δ) * t.val) • h) := by
    have hdx_split : dx = Real.exp (-η * t.val) • ((u₁ - u₀) t, (0 : P)) + ((0 : Z), h) := by
      refine Prod.ext ?_ ?_ <;> simp [dx, dz]
    rw [hdx_split, map_add, map_smul, smul_add, smul_smul, ← Real.exp_add,
      show η * t.val + (-η * t.val) = 0 by ring, Real.exp_zero, one_smul,
      zero_mul, Real.exp_zero, one_smul, smul_apply, dzProjCLM_apply, dpProjCLM_apply]
    congr 1
    have heq_p : ((0 : Z), Real.exp ((η - Δ) * t.val) • h) = Real.exp ((η - Δ) * t.val) • ((0 : Z), h) := by
      refine Prod.ext (by simp) rfl
    rw [heq_p, map_smul, smul_smul, ← Real.exp_add,
      show Δ * t.val + (η - Δ) * t.val = η * t.val by ring]
  have hpt_eq :
      (compHistP η η N (u₁, p₀ + h) - compHistP η η N (u₀, p₀) -
        histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u₀, p₀)) (u₁ - u₀) -
        histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (uα₀, p₀))
          (constHistCLM P (η - Δ) (sub_nonneg.mpr hΔ_le_η) h)) t =
      Real.exp (η * t.val) • (N (x0 + dx) - N x0 - fderiv ℝ N x0 dx) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, he1, he2,
      histPointwiseMul_apply, he3, he4, constHistCLM_apply, Function.comp_apply]
    rw [huc t, ← hsum_eq, smul_sub, smul_sub, hlin_eq]
    have hsub_u : u₁ t - u₀ t = (u₁ - u₀) t := rfl
    rw [hsub_u]
    abel
  have hnorm_eq :
      ‖(compHistP η η N (u₁, p₀ + h) - compHistP η η N (u₀, p₀) -
        histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u₀, p₀)) (u₁ - u₀) -
        histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (uα₀, p₀))
          (constHistCLM P (η - Δ) (sub_nonneg.mpr hΔ_le_η) h)) t‖ =
      Real.exp (η * t.val) * ‖N (x0 + dx) - N x0 - fderiv ℝ N x0 dx‖ := by
    rw [hpt_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htay : ‖N (x0 + dx) - N x0 - fderiv ℝ N x0 dx‖ ≤ M₂ * ‖dx‖ ^ 2 :=
    norm_taylor_rem_of_D2 (convex_univ.prod hU_conv) hM₂ hNd hDNd hD2_bd
      (show x0 ∈ univ ×ˢ U from ⟨trivial, hp₀⟩)
      (show x0 + dx ∈ univ ×ˢ U from ⟨trivial, hp_h⟩)
  have hdx_le : ‖dx‖ ≤ Real.exp (-α₀ * t.val) * ((C + 1) * ‖h‖) := by
    have ht_le : t.val ≤ 0 := t.property
    have he1_ge : 1 ≤ Real.exp (-α₀ * t.val) := Real.one_le_exp (by nlinarith [hα₀0, ht_le])
    change max ‖dz‖ ‖h‖ ≤ _
    rw [show dz = Real.exp (-α₀ * t.val) • (uα₁ - uα₀) t from hdu_c t,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact max_le
      (mul_le_mul_of_nonneg_left
        ((BoundedContinuousFunction.norm_coe_le_norm _ t).trans hα_bd |>.trans (by nlinarith [norm_nonneg h]))
        (Real.exp_pos _).le)
      ((show ‖h‖ ≤ (C + 1) * ‖h‖ by nlinarith [hC_nn, norm_nonneg h]).trans
        (le_mul_of_one_le_left (by positivity) he1_ge))
  have hdx_sq : ‖dx‖ ^ 2 ≤ Real.exp ((2 : ℕ) * (-α₀ * t.val)) * ((C + 1) ^ 2 * ‖h‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hdx_le 2
    rwa [mul_pow, mul_pow, ← Real.exp_nat_mul] at this
  rw [hnorm_eq]
  calc Real.exp (η * t.val) * ‖N (x0 + dx) - N x0 - fderiv ℝ N x0 dx‖
      ≤ Real.exp (η * t.val) * (M₂ * (Real.exp ((2 : ℕ) * (-α₀ * t.val)) * ((C + 1) ^ 2 * ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (htay.trans (mul_le_mul_of_nonneg_left hdx_sq hM₂)) (Real.exp_pos _).le
    _ = M₂ * (C + 1) ^ 2 * (Real.exp ((η - 2 * α₀) * t.val) * ‖h‖ ^ 2) := by
        rw [show (η - 2 * α₀) * t.val = η * t.val + (2 : ℕ) * (-α₀ * t.val) by push_cast; ring,
          Real.exp_add]; ring
    _ ≤ M₂ * (C + 1) ^ 2 * (1 * ‖h‖ ^ 2) := by
        gcongr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hη_ge_2α₀) t.property)
    _ = M₂ * (C + 1) ^ 2 * ‖h‖ ^ 2 := by ring

/-- `ContDiffOn ℝ m` regularity of the nonlinear weighted-history fixed point `u p η`,
using `contDiffOn_compHistP` and `contDiffOn_linear_scale_fix` with weight multiplier `nlWeight m`. -/
theorem contDiffOn_nonlinear_scale_fix :
    ∀ (m : ℕ) {Z W P : Type}
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      {U : Set P} (_hU_open : IsOpen U) (_hU_conv : Convex ℝ U)
      {N : Z × P → W} (_hN : ScaleSmoothOn m (univ ×ˢ U) N)
      {Lz : ℝ} (_hLz : 0 ≤ Lz)
      (_hN_lipz : ∀ z : Z, ∀ p ∈ U, ‖fderiv ℝ (fun z' => N (z', p)) z‖ ≤ Lz)
      {ηmin ηmax η₀ : ℝ} (_hηmin_nn : 0 ≤ ηmin) (_hη₀_pos : 0 < η₀) (_hη₀_ge : ηmin ≤ η₀)
      (K : ∀ η, Hist W →L[ℝ] Hist Z)
      (_hK_norm : ∀ η ∈ Icc ηmin ηmax, ‖K η‖ * Lz ≤ 1 / 2)
      (_hK_compat : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        (histEmbed Z h).comp (K α) = (K β).comp (histEmbed W h))
      (L₀ : P → ∀ η, Hist Z)
      (_hL₀_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        histEmbed Z h (L₀ p α) = L₀ p β)
      (_hL₀_smooth : ∀ η ∈ Icc η₀ ηmax, ContDiffOn ℝ m (fun p => L₀ p η) U)
      (u : P → ∀ η, Hist Z)
      (_hu_fix : ∀ p ∈ U, ∀ η ∈ Icc ηmin ηmax,
        u p η = L₀ p η + K η (compHistP η η N (u p η, p))),
      ∀ η ∈ Icc (nlWeight m * η₀) ηmax, ContDiffOn ℝ m (fun p => u p η) U := by
  intro m
  induction m with
  | zero =>
    intro Z W P _ _ _ _ _ _ _ U hU_open hU_conv N hN Lz hLz hN_lipz ηmin ηmax η₀ hηmin_nn hη₀_pos hη₀_ge K hK_norm hK_compat L₀ hL₀_compat hL₀_smooth u hu_fix η hη
    obtain ⟨M₀, hM₀, hN_bd⟩ := hN.of_zero_bound
    obtain ⟨M₁, hM₁, hDN_bd⟩ := hN.fderiv_bound
    have hη_ge : 2 * η₀ ≤ η := by simpa [nlWeight] using hη.1
    have hη_mem : η ∈ Icc ηmin ηmax := ⟨by linarith, hη.2⟩
    have hη0 : 0 ≤ η := hηmin_nn.trans hη_mem.1
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p₀ hp₀
    have hL_c := (contDiffOn_zero.mp (hL₀_smooth η ⟨by linarith, hη.2⟩)) p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousWithinAt_iff.mp hL_c (ε / 4) (by positivity)
    set δ₂ : ℝ := ε / (4 * (‖K η‖ * M₁ + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun p hp hdist => ?_⟩
    have hK_diff := nlScale_K_lip_pair hU_open hU_conv hN.contDiffOn_one hM₀ hN_bd hDN_bd
      hLz hN_lipz hη0 (K η) (hK_norm η hη_mem) (w₁ := u p η) (w₂ := u p₀ η) hp hp₀
    have hsub_u : ‖u p η - u p₀ η‖ ≤ ‖L₀ p η - L₀ p₀ η‖ +
        ((1 / 2) * ‖u p η - u p₀ η‖ + (‖K η‖ * M₁) * ‖p - p₀‖) := by
      have heq_u : u p η - u p₀ η = (L₀ p η - L₀ p₀ η) +
          (K η (compHistP η η N (u p η, p)) - K η (compHistP η η N (u p₀ η, p₀))) := by
        conv_lhs => rw [hu_fix p hp η hη_mem, hu_fix p₀ hp₀ η hη_mem]
        abel
      calc ‖u p η - u p₀ η‖
          = ‖(L₀ p η - L₀ p₀ η) + (K η (compHistP η η N (u p η, p)) - K η (compHistP η η N (u p₀ η, p₀)))‖ :=
              congrArg (‖·‖) heq_u
        _ ≤ ‖L₀ p η - L₀ p₀ η‖ + ‖K η (compHistP η η N (u p η, p)) - K η (compHistP η η N (u p₀ η, p₀))‖ :=
              norm_add_le _ _
        _ ≤ ‖L₀ p η - L₀ p₀ η‖ + ((1 / 2) * ‖u p η - u p₀ η‖ + (‖K η‖ * M₁) * ‖p - p₀‖) :=
              add_le_add le_rfl hK_diff
    have h1 : ‖L₀ p η - L₀ p₀ η‖ < ε / 4 := by
      have := hd₁ hp (hdist.trans_le (min_le_left _ _)); rwa [dist_eq_norm] at this
    have h2 : (‖K η‖ * M₁) * ‖p - p₀‖ < ε / 4 := by
      have hd : ‖p - p₀‖ < δ₂ := by rw [← dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
      have hpos : 0 < ‖K η‖ * M₁ + 1 := by positivity
      calc (‖K η‖ * M₁) * ‖p - p₀‖
          ≤ (‖K η‖ * M₁ + 1) * ‖p - p₀‖ := by gcongr; linarith
        _ < (‖K η‖ * M₁ + 1) * δ₂ := by gcongr
        _ = ε / 4 := by simp only [δ₂]; field_simp [hpos.ne']
    rw [dist_eq_norm]; linarith
  | succ m ih =>
    intro Z W P _ _ _ _ _ _ _ U hU_open hU_conv N hN Lz hLz hN_lipz ηmin ηmax η₀ hηmin_nn hη₀_pos hη₀_ge K hK_norm hK_compat L₀ hL₀_compat hL₀_smooth u hu_fix η hη
    obtain ⟨hN_cd, ⟨M₀, hM₀, hN_bd⟩, ⟨M₁, hM₁, hDN_bd⟩, ⟨M₂, hM₂, hD2_bd⟩, hDN_sm⟩ := hN
    have hN_m : ScaleSmoothOn m (univ ×ˢ U) N := ScaleSmoothOn.of_succ
      ⟨hN_cd, ⟨M₀, hM₀, hN_bd⟩, ⟨M₁, hM₁, hDN_bd⟩, ⟨M₂, hM₂, hD2_bd⟩, hDN_sm⟩
    set α₀ : ℝ := (nlWeight m : ℝ) * η₀
    set Δ : ℝ := ((m + 1 : ℕ) : ℝ) * α₀
    set η₁ : ℝ := α₀ + Δ
    have hα₀_pos : 0 < α₀ := mul_pos (Nat.cast_pos.mpr (nlWeight_pos m)) hη₀_pos
    have hΔ_pos : 0 < Δ := by positivity
    have hα₀_ge_η₀ : η₀ ≤ α₀ := by
      have : (1 : ℝ) ≤ (nlWeight m : ℝ) := by exact_mod_cast nlWeight_pos m
      nlinarith
    have hη_ge_lin : η₁ + ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Δ ≤ η := by
      have hnl : (nlWeight (m + 1) : ℝ) =
          (((m + 2 : ℕ) : ℝ) + ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (nlWeight m : ℝ) := by
        simp [nlWeight]
      have heq : η₁ + ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Δ = (nlWeight (m + 1) : ℝ) * η₀ := by
        simp only [η₁, Δ, α₀, hnl]; push_cast; ring
      linarith [hη.1]
    have hη_ge_2α₀ : 2 * α₀ ≤ η := by
      have h1 : α₀ ≤ Δ := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have : 0 ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Δ := by positivity
      linarith
    have hα₀_mem : α₀ ∈ Icc ηmin ηmax := ⟨hη₀_ge.trans hα₀_ge_η₀, by linarith [hη.2, hη_ge_lin, hΔ_pos]⟩
    have hη₁_mem : η₁ ∈ Icc ηmin ηmax := ⟨by linarith [hα₀_mem.1, hΔ_pos], by
      have : 0 ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Δ := by positivity
      linarith [hη.2, hη_ge_lin]⟩
    have hη_mem : η ∈ Icc ηmin ηmax := ⟨by linarith [hα₀_mem.1, hη_ge_2α₀, hα₀_pos], hη.2⟩
    have hu_α₀_smooth : ContDiffOn ℝ m (fun p => u p α₀) U :=
      ih hU_open hU_conv hN_m hLz hN_lipz hηmin_nn hη₀_pos hη₀_ge K hK_norm hK_compat L₀ hL₀_compat
        (fun η' hη' => (hL₀_smooth η' hη').of_le (by exact_mod_cast Nat.le_succ m))
        u hu_fix α₀ ⟨le_rfl, hα₀_mem.2⟩
    have hDN_z_sm : ScaleSmoothOn m (univ ×ˢ U) (dzProjCLM Z P W ∘ fderiv ℝ N) :=
      ScaleSmoothOn.comp_clm_right (isOpen_univ.prod hU_open) (dzProjCLM Z P W) hDN_sm
    have hDN_p_sm : ScaleSmoothOn m (univ ×ˢ U) (dpProjCLM Z P W ∘ fderiv ℝ N) :=
      ScaleSmoothOn.comp_clm_right (isOpen_univ.prod hU_open) (dpProjCLM Z P W) hDN_sm
    have hdz_bd : ∀ x ∈ univ ×ˢ U, ‖(dzProjCLM Z P W ∘ fderiv ℝ N) x‖ ≤ M₁ := fun x hx => by
      change ‖dzProjCLM Z P W (fderiv ℝ N x)‖ ≤ M₁
      exact (ContinuousLinearMap.le_opNorm (dzProjCLM Z P W) (fderiv ℝ N x)).trans
        ((mul_le_mul (norm_dzProjCLM_le Z P W) (hDN_bd x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul M₁))
    have hdp_bd : ∀ x ∈ univ ×ˢ U, ‖(dpProjCLM Z P W ∘ fderiv ℝ N) x‖ ≤ M₁ := fun x hx => by
      change ‖dpProjCLM Z P W (fderiv ℝ N x)‖ ≤ M₁
      exact (ContinuousLinearMap.le_opNorm (dpProjCLM Z P W) (fderiv ℝ N x)).trans
        ((mul_le_mul (norm_dpProjCLM_le Z P W) (hDN_bd x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul M₁))
    have hN_cd1 : ContDiffOn ℝ 1 N (univ ×ˢ U) := hN_cd.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have hu_c : ∀ p ∈ U, ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        histEmbed Z h (u p α) = u p β :=
      fun p hp α β h hα hβ => nlScale_compat hU_open hN_cd1 hM₀ hN_bd hLz hN_lipz
        hηmin_nn K hK_norm hK_compat L₀ hL₀_compat u hu_fix hp h hα hβ
    let S' := (histScale Z).clm P
    let A_p : P → ∀ η', Hist Z →L[ℝ] Hist Z := fun p η' =>
      if η' ∈ Icc ηmin ηmax then
        (K η').comp (histPointwiseMul Z W (compHistP η' 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p η', p)))
      else 0
    let A' : P → ∀ η', (P →L[ℝ] Hist Z) →L[ℝ] (P →L[ℝ] Hist Z) := fun p η' => postCompCLM (A_p p η')
    let B' : P → ∀ η', (P →L[ℝ] Hist Z) := fun p η' =>
      if hη' : η' ∈ Icc η₁ ηmax then
        (K η').comp ((histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p α₀, p))).comp
          (constHistCLM P (η' - Δ) (by linarith [hη'.1]))) +
        fderiv ℝ (fun p' => L₀ p' η') p
      else 0
    have hA_p_norm : ∀ p ∈ U, ∀ η' ∈ Icc ηmin ηmax, ‖A_p p η'‖ ≤ 1 / 2 := by
      intro p hp η' hη'
      simp only [A_p, ite_eq_left hη']
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hmul_le : ‖histPointwiseMul Z W (compHistP η' 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p η', p))‖ ≤ Lz := by
        refine ((histPointwiseMul Z W).le_opNorm _).trans ?_
        have hhm : ‖histPointwiseMul Z W‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        have hc_le : ‖compHistP η' 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p η', p)‖ ≤ Lz := by
          refine (BoundedContinuousFunction.norm_le hLz).mpr fun t => ?_
          rw [compHistP_eval_U hU_open hDN_z_sm.contDiffOn_one.continuousOn hdz_bd hM₁ le_rfl hp t,
            zero_mul, Real.exp_zero, one_smul]
          have hdz_eq : dzProjCLM Z P W (fderiv ℝ N (Real.exp (-η' * t.val) • u p η' t, p)) =
              fderiv ℝ (fun z' => N (z', p)) (Real.exp (-η' * t.val) • u p η' t) := by
            set z0 : Z := Real.exp (-η' * t.val) • u p η' t
            have hd := (hN_cd.differentiableOn (by simp) (z0, p) ⟨trivial, hp⟩).differentiableAt
              ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hp⟩)
            have hg : HasFDerivAt (fun x : Z => (x, p))
                ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] P)) z0 :=
              (hasFDerivAt_id z0).prodMk (hasFDerivAt_const p z0)
            have h1 := (hd.hasFDerivAt.comp z0 hg).fderiv
            rw [show (fun z' : Z => N (z', p)) = N ∘ fun x : Z => (x, p) from rfl, h1]
            ext z; simp [dzProjCLM_apply]
          change ‖dzProjCLM Z P W (fderiv ℝ N (Real.exp (-η' * t.val) • u p η' t, p))‖ ≤ Lz
          rw [hdz_eq]; exact hN_lipz _ p hp
        nlinarith [norm_nonneg (compHistP η' 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p η', p))]
      exact (mul_le_mul_of_nonneg_left hmul_le (norm_nonneg _)).trans (hK_norm η' hη')
    have hA'_norm : ∀ p ∈ U, ∀ η' ∈ Icc ηmin ηmax, ‖A' p η'‖ ≤ 1 / 2 := fun p hp η' hη' =>
      (norm_postCompCLM_le _).trans (hA_p_norm p hp η' hη')
    have hA_p_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        (histEmbed Z h).comp (A_p p α) = (A_p p β).comp (histEmbed Z h) := by
      intro p hp α β h hα hβ; ext w t
      simp only [A_p, ite_eq_left hα, ite_eq_left hβ, ContinuousLinearMap.comp_apply]
      have hkc := congr_arg (fun T => T (histPointwiseMul Z W
          (compHistP α 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p α, p)) w)) (hK_compat α β h hα hβ)
      simp only [ContinuousLinearMap.comp_apply] at hkc
      rw [hkc]; congr 2; ext s
      simp only [histEmbed_apply, histPointwiseMul_apply,
        compHistP_eval_U hU_open hDN_z_sm.contDiffOn_one.continuousOn hdz_bd hM₁ le_rfl hp s,
        zero_mul, Real.exp_zero, one_smul]
      have huc : Real.exp (-β * s.val) • histEmbed Z h (u p α) s = Real.exp (-α * s.val) • u p α s := by
        rw [histEmbed_apply, smul_smul, ← Real.exp_add]; congr 2; ring
      rw [← hu_c p hp α β h hα hβ, huc, map_smul]
    have hA'_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        (S'.J h).comp (A' p α) = (A' p β).comp (S'.J h) := by
      intro p hp α β h hα hβ
      refine ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun q => ?_
      change histEmbed Z h ((A_p p α) (L q)) = (A_p p β) (histEmbed Z h (L q))
      exact congrArg (fun T : Hist Z →L[ℝ] Hist Z => T (L q)) (hA_p_compat p hp α β h hα hβ)
    have hA_p_smooth : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        α + Δ ≤ β → ContDiffOn ℝ m (fun p => (histEmbed Z h).comp (A_p p α)) U := by
      intro α β h hα hβ hstep
      have hβα_ge : ((m + 1 : ℕ) : ℝ) * α₀ ≤ β - α := by linarith
      have hcd_rhs : ContDiffOn ℝ m (fun p =>
          postCompCLM (P := Hist Z) (K β) (histPointwiseMul Z W
            (compHistP α₀ (β - α) (dzProjCLM Z P W ∘ fderiv ℝ N) (u p α₀, p)))) U := by
        have hblm1 : IsBoundedLinearMap ℝ (postCompCLM (P := Hist Z) (K β)) :=
          ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
            ⟨‖K β‖ + 1, by positivity, fun L => (ContinuousLinearMap.opNorm_comp_le (K β) L).trans
              (by nlinarith [norm_nonneg L])⟩⟩
        have hblm2 : IsBoundedLinearMap ℝ (histPointwiseMul Z W) :=
          ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
            ⟨1, one_pos, fun A => by
              rw [one_mul]; exact ((histPointwiseMul Z W).le_opNorm A).trans
                ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
                  (norm_nonneg A)).trans_eq (one_mul _))⟩⟩
        exact hblm1.contDiff.comp_contDiffOn (hblm2.contDiff.comp_contDiffOn
          ((contDiffOn_compHistP m hU_open hU_conv hDN_z_sm hα₀_pos hβα_ge).comp
            (hu_α₀_smooth.prodMk contDiffOn_id) (fun p hp => ⟨trivial, hp⟩)))
      refine hcd_rhs.congr fun p hp => ?_
      ext w t
      simp only [A_p, ite_eq_left hα, ContinuousLinearMap.comp_apply, postCompCLM_apply]
      have hkc := congr_arg (fun T => T (histPointwiseMul Z W
          (compHistP α 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p α, p)) w)) (hK_compat α β h hα hβ)
      simp only [ContinuousLinearMap.comp_apply] at hkc
      rw [hkc]; congr 2; ext s
      simp only [histEmbed_apply, histPointwiseMul_apply,
        compHistP_eval_U hU_open hDN_z_sm.contDiffOn_one.continuousOn hdz_bd hM₁ le_rfl hp s,
        compHistP_eval_U hU_open hDN_z_sm.contDiffOn_one.continuousOn hdz_bd hM₁ (by linarith [hstep, hΔ_pos] : 0 ≤ β - α) hp s,
        zero_mul, Real.exp_zero, one_smul]
      have huc : Real.exp (-α * s.val) • u p α s = Real.exp (-α₀ * s.val) • u p α₀ s := by
        by_cases hle : α₀ ≤ α
        · rw [← hu_c p hp α₀ α hle hα₀_mem hα, histEmbed_apply, smul_smul, ← Real.exp_add]; congr 2; ring
        · rw [← hu_c p hp α α₀ (le_of_not_ge hle) hα hα₀_mem, histEmbed_apply, smul_smul, ← Real.exp_add]; congr 2; ring
      rw [huc, smul_apply]
    have hA'_smooth : ∀ α β (h : α ≤ β), α ∈ Icc ηmin ηmax → β ∈ Icc ηmin ηmax →
        α + Δ ≤ β → ContDiffOn ℝ m (fun p => (S'.J h).comp (A' p α)) U := by
      intro α β h hα hβ hstep
      have heq : (fun p => (S'.J h).comp (A' p α)) =
          postCompLiftCLM P (Hist Z) (Hist Z) ∘ fun p => (histEmbed Z h).comp (A_p p α) := by
        funext p; ext L q; simp [S', BanachScale.clm, histScale, A', postCompLiftCLM_apply, postCompCLM_apply]
      rw [heq]
      have hblm : IsBoundedLinearMap ℝ (postCompLiftCLM P (Hist Z) (Hist Z)) :=
        ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
          ⟨1, one_pos, fun T => by
            rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun L =>
              ContinuousLinearMap.opNorm_comp_le T L⟩⟩
      exact hblm.contDiff.comp_contDiffOn (hA_p_smooth α β h hα hβ hstep)
    have hB'_compat : ∀ p ∈ U, ∀ α β (h : α ≤ β),
        α ∈ Icc η₁ ηmax → β ∈ Icc η₁ ηmax → S'.J h (B' p α) = B' p β := by
      intro p hp α β h hα hβ
      have hα_m : α ∈ Icc ηmin ηmax := ⟨by linarith [hα.1], hα.2⟩
      have hβ_m : β ∈ Icc ηmin ηmax := ⟨by linarith [hβ.1], hβ.2⟩
      ext q
      simp only [S', BanachScale.clm, histScale, postCompCLM_apply, B', hα, hβ, ↓reduceDIte,
        ContinuousLinearMap.comp_apply, map_add, add_apply]
      congr 1
      · have hkc := congr_arg (fun T => T (histPointwiseMul P W
            (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p α₀, p))
            (constHistCLM P (α - Δ) (by linarith [hα.1]) q))) (hK_compat α β h hα_m hβ_m)
        simp only [ContinuousLinearMap.comp_apply] at hkc
        rw [hkc]; congr 2; ext s
        simp only [histEmbed_apply, histPointwiseMul_apply, constHistCLM_apply,
          map_smul, smul_smul, ← Real.exp_add]
        congr 2; ring
      · have heqL : (fun p' => L₀ p' β) =ᶠ[𝓝 p] (histEmbed Z h) ∘ (fun p' => L₀ p' α) :=
          eventually_of_mem (hU_open.mem_nhds hp) fun p' hp' => (hL₀_compat p' hp' α β h hα_m hβ_m).symm
        have hdL := ((hL₀_smooth α ⟨by linarith [hα.1], hα.2⟩).differentiableOn
          (by simp) p hp).differentiableAt (hU_open.mem_nhds hp)
        have hfd := (histEmbed Z h).hasFDerivAt.comp p hdL.hasFDerivAt
        rw [heqL.fderiv_eq, hfd.fderiv]; rfl
    have hB'_smooth : ∀ η' ∈ Icc η₁ ηmax, ContDiffOn ℝ m (fun p => B' p η') U := by
      intro η' hη'
      have hDp_cd : ContDiffOn ℝ m (fun p =>
          compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p α₀, p)) U :=
        (contDiffOn_compHistP m hU_open hU_conv hDN_p_sm hα₀_pos (le_refl _)).comp
          (hu_α₀_smooth.prodMk contDiffOn_id) (fun p hp => ⟨trivial, hp⟩)
      let hpre : (Hist P →L[ℝ] Hist W) →L[ℝ] (P →L[ℝ] Hist Z) :=
        LinearMap.mkContinuous
          { toFun := fun (T : Hist P →L[ℝ] Hist W) =>
              (K η').comp (T.comp (constHistCLM P (η' - Δ) (by linarith [hη'.1])))
            map_add' := fun (T₁ T₂ : Hist P →L[ℝ] Hist W) => by ext q t; simp
            map_smul' := fun r (T : Hist P →L[ℝ] Hist W) => by ext q t; simp }
          ‖K η'‖ fun (T : Hist P →L[ℝ] Hist W) => by
            refine (ContinuousLinearMap.opNorm_comp_le (K η') _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (ContinuousLinearMap.opNorm_comp_le T _).trans ?_
            have hc : ‖constHistCLM P (η' - Δ) (by linarith [hη'.1])‖ ≤ 1 :=
              LinearMap.mkContinuous_norm_le _ zero_le_one _
            nlinarith [norm_nonneg T]
      have ht1 : ContDiffOn ℝ m (fun p =>
          hpre (histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p α₀, p)))) U := by
        have hblm1 : IsBoundedLinearMap ℝ hpre :=
          ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
            ⟨‖hpre‖ + 1, by positivity, fun T => (hpre.le_opNorm T).trans (by nlinarith [norm_nonneg T])⟩⟩
        have hblm2 : IsBoundedLinearMap ℝ (histPointwiseMul P W) :=
          ⟨⟨fun x y => map_add _ x y, fun r x => map_smul _ r x⟩,
            ⟨1, one_pos, fun A => by
              rw [one_mul]; exact ((histPointwiseMul P W).le_opNorm A).trans
                ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
                  (norm_nonneg A)).trans_eq (one_mul _))⟩⟩
        exact hblm1.contDiff.comp_contDiffOn (hblm2.contDiff.comp_contDiffOn hDp_cd)
      have ht2 : ContDiffOn ℝ m (fun p => fderiv ℝ (fun p' => L₀ p' η') p) U :=
        (hL₀_smooth η' ⟨by linarith [hη'.1], hη'.2⟩).fderiv_of_isOpen hU_open (le_refl _)
      exact (ht1.add ht2).congr fun p _ => by simp only [B', hη', ↓reduceDIte, hpre]; rfl
    let Wf : P → ∀ η', (P →L[ℝ] Hist Z) := fun p η' =>
      if h : η' ∈ Icc ηmin ηmax ∧ p ∈ U then
        linFix (A' p η') (hA'_norm p h.2 η' h.1) (B' p η')
      else 0
    have hWf_fix : ∀ p ∈ U, ∀ η' ∈ Icc ηmin ηmax, Wf p η' = A' p η' (Wf p η') + B' p η' :=
      fun p hp η' hη' => by
        simp only [Wf, hη', hp, and_self, ↓reduceDIte]
        exact linFix_eq (A' p η') (hA'_norm p hp η' hη') (B' p η')
    have hWf_smooth : ContDiffOn ℝ m (fun p => Wf p η) U :=
      contDiffOn_linear_scale_fix m S' hU_open (by linarith : ηmin ≤ η₁) hΔ_pos
        A' hA'_norm hA'_compat hA'_smooth B' hB'_compat hB'_smooth Wf hWf_fix η ⟨hη_ge_lin, hη.2⟩
    have hderiv : ∀ p₀ ∈ U, HasFDerivAt (fun p => u p η) (Wf p₀ η) p₀ := by
      intro p₀ hp₀
      have hη0 : 0 ≤ η := by linarith
      have hα₀0 : 0 ≤ α₀ := hα₀_pos.le
      have hη₁_le : η₁ ≤ η := by
        have : 0 ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Δ := by positivity
        linarith
      have hlip_α₀ : ∃ C ≥ (0 : ℝ), ∀ᶠ h in 𝓝 (0 : P),
          p₀ + h ∈ U ∧ ‖u (p₀ + h) α₀ - u p₀ α₀‖ ≤ C * ‖h‖ := by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀
        have hdL₀ : HasFDerivAt (fun p => L₀ p α₀) (fderiv ℝ (fun p => L₀ p α₀) p₀) p₀ :=
          (((hL₀_smooth α₀ ⟨hα₀_ge_η₀, hα₀_mem.2⟩).differentiableOn
            (by simp) p₀ hp₀).differentiableAt (hU_open.mem_nhds hp₀)).hasFDerivAt
        have hL₀_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdL₀) one_pos
        refine ⟨2 * (‖fderiv ℝ (fun p => L₀ p α₀) p₀‖ + 1 + ‖K α₀‖ * M₁), by positivity, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : P) hr_pos, hL₀_ev] with h hh hLb
        have hmem_b : p₀ + h ∈ Metric.ball p₀ r := by simpa [dist_eq_norm] using hh
        have hpU : p₀ + h ∈ U := hr_sub hmem_b
        refine ⟨hpU, ?_⟩
        have hsub_K := nlScale_K_lip_pair hU_open hU_conv hN_cd1 hM₀ hN_bd hDN_bd
          hLz hN_lipz hα₀0 (K α₀) (hK_norm α₀ hα₀_mem)
          (w₁ := u (p₀ + h) α₀) (w₂ := u p₀ α₀) hpU hp₀
        rw [add_sub_cancel_left] at hsub_K
        have heq : u (p₀ + h) α₀ - u p₀ α₀ = (L₀ (p₀ + h) α₀ - L₀ p₀ α₀) +
            (K α₀ (compHistP α₀ α₀ N (u (p₀ + h) α₀, p₀ + h)) - K α₀ (compHistP α₀ α₀ N (u p₀ α₀, p₀))) := by
          conv_lhs => rw [hu_fix (p₀ + h) hpU α₀ hα₀_mem, hu_fix p₀ hp₀ α₀ hα₀_mem]
          abel
        have htri := norm_add_le (L₀ (p₀ + h) α₀ - L₀ p₀ α₀)
          (K α₀ (compHistP α₀ α₀ N (u (p₀ + h) α₀, p₀ + h)) - K α₀ (compHistP α₀ α₀ N (u p₀ α₀, p₀)))
        rw [← heq] at htri
        have hLbd : ‖L₀ (p₀ + h) α₀ - L₀ p₀ α₀‖ ≤ (‖fderiv ℝ (fun p => L₀ p α₀) p₀‖ + 1) * ‖h‖ := by
          have ht := norm_add_le (L₀ (p₀ + h) α₀ - L₀ p₀ α₀ - fderiv ℝ (fun p => L₀ p α₀) p₀ h)
            (fderiv ℝ (fun p => L₀ p α₀) p₀ h)
          rw [sub_add_cancel] at ht
          linarith [(fderiv ℝ (fun p => L₀ p α₀) p₀).le_opNorm h]
        linarith
      obtain ⟨C, hC_nn, hC_ev⟩ := hlip_α₀
      have hdLη : HasFDerivAt (fun p => L₀ p η) (fderiv ℝ (fun p => L₀ p η) p₀) p₀ :=
        (((hL₀_smooth η ⟨by linarith, hη.2⟩).differentiableOn
          (by simp) p₀ hp₀).differentiableAt (hU_open.mem_nhds hp₀)).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hLη_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdLη) (by positivity : 0 < c / 4)
      set r_rem : ℝ := c / (4 * (‖K η‖ * M₂ * (C + 1) ^ 2 + 1))
      filter_upwards [hC_ev, hLη_ev, Metric.ball_mem_nhds (0 : P) (by positivity : 0 < r_rem)] with h ⟨hp_h, hα_bd⟩ hL_bd hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hres : (u (p₀ + h) η - u p₀ η - Wf p₀ η h) -
          A_p p₀ η (u (p₀ + h) η - u p₀ η - Wf p₀ η h) =
          (L₀ (p₀ + h) η - L₀ p₀ η - fderiv ℝ (fun p => L₀ p η) p₀ h) +
          K η (compHistP η η N (u (p₀ + h) η, p₀ + h) - compHistP η η N (u p₀ η, p₀) -
            histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p₀ η, p₀))
              (u (p₀ + h) η - u p₀ η) -
            histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p₀ α₀, p₀))
              (constHistCLM P (η - Δ) (by linarith [hη.1]) h)) := by
        have hw0 : Wf p₀ η h - A_p p₀ η (Wf p₀ η h) = B' p₀ η h := by
          have := congr_arg (fun L : P →L[ℝ] Hist Z => L h) (sub_eq_of_eq_add' (hWf_fix p₀ hp₀ η hη_mem))
          simpa [A', postCompCLM_apply] using this
        have hB'eq : B' p₀ η h =
            K η (histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p₀ α₀, p₀))
              (constHistCLM P (η - Δ) (by linarith [hη.1]) h)) +
            fderiv ℝ (fun p => L₀ p η) p₀ h := by
          simp [B', dite_eq_left (⟨hη₁_le, hη.2⟩ : η ∈ Icc η₁ ηmax)]
        have hA0eq : A_p p₀ η (u (p₀ + h) η - u p₀ η) =
            K η (histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p₀ η, p₀))
              (u (p₀ + h) η - u p₀ η)) := by
          simp only [A_p, ite_eq_left hη_mem, ContinuousLinearMap.comp_apply]
        calc (u (p₀ + h) η - u p₀ η - Wf p₀ η h) - A_p p₀ η (u (p₀ + h) η - u p₀ η - Wf p₀ η h)
            = (u (p₀ + h) η - u p₀ η) - (Wf p₀ η h - A_p p₀ η (Wf p₀ η h)) - A_p p₀ η (u (p₀ + h) η - u p₀ η) := by
                rw [map_sub]; abel
          _ = (L₀ (p₀ + h) η - L₀ p₀ η + K η (compHistP η η N (u (p₀ + h) η, p₀ + h) - compHistP η η N (u p₀ η, p₀))) -
              B' p₀ η h - A_p p₀ η (u (p₀ + h) η - u p₀ η) := by
                have h1 := hu_fix (p₀ + h) hp_h η hη_mem
                have h2 := hu_fix p₀ hp₀ η hη_mem
                have hsub : u (p₀ + h) η - u p₀ η =
                    L₀ (p₀ + h) η - L₀ p₀ η +
                    K η (compHistP η η N (u (p₀ + h) η, p₀ + h) - compHistP η η N (u p₀ η, p₀)) := by
                  rw [map_sub]
                  calc u (p₀ + h) η - u p₀ η
                      = (L₀ (p₀ + h) η + K η (compHistP η η N (u (p₀ + h) η, p₀ + h))) -
                        (L₀ p₀ η + K η (compHistP η η N (u p₀ η, p₀))) := by congr 1
                    _ = _ := by abel
                rw [hw0]
                exact congrArg (fun x => x - B' p₀ η h - A_p p₀ η (u (p₀ + h) η - u p₀ η)) hsub
          _ = _ := by
                rw [hB'eq, hA0eq]
                simp only [map_sub]
                abel
      have hrem_bd : ‖compHistP η η N (u (p₀ + h) η, p₀ + h) - compHistP η η N (u p₀ η, p₀) -
          histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p₀ η, p₀))
            (u (p₀ + h) η - u p₀ η) -
          histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p₀ α₀, p₀))
            (constHistCLM P (η - Δ) (by linarith [hη.1]) h)‖ ≤ M₂ * (C + 1) ^ 2 * ‖h‖ ^ 2 :=
        nlScale_rem_bd hU_open hU_conv (hN_cd.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
          hM₀ hM₁ hM₂ hN_bd hdz_bd hdp_bd hD2_bd hDN_sm.contDiffOn_one
          hη0 hα₀0 hΔ_pos.le (by linarith [hη.1]) hη_ge_2α₀ hC_nn hp₀ hp_h
          (fun t => by
            rw [← hu_c p₀ hp₀ α₀ η (by linarith) hα₀_mem hη_mem, histEmbed_apply, smul_smul, ← Real.exp_add]
            congr 2; ring)
          (fun t => by
            rw [← hu_c (p₀ + h) hp_h α₀ η (by linarith) hα₀_mem hη_mem,
              ← hu_c p₀ hp₀ α₀ η (by linarith) hα₀_mem hη_mem,
              ← map_sub, histEmbed_apply, smul_smul, ← Real.exp_add]
            congr 2; ring)
          hα_bd
      have hnorm := norm_le_two_mul_of_sub_le (hA_p_norm p₀ hp₀ η hη_mem) hres
      set rem_val : Hist W :=
        compHistP η η N (u (p₀ + h) η, p₀ + h) - compHistP η η N (u p₀ η, p₀) -
          histPointwiseMul Z W (compHistP η 0 (dzProjCLM Z P W ∘ fderiv ℝ N) (u p₀ η, p₀))
            (u (p₀ + h) η - u p₀ η) -
          histPointwiseMul P W (compHistP α₀ Δ (dpProjCLM Z P W ∘ fderiv ℝ N) (u p₀ α₀, p₀))
            (constHistCLM P (η - Δ) (by linarith [hη.1]) h)
      have hK_rem : ‖K η rem_val‖ ≤ (c / 4) * ‖h‖ := by
        calc ‖K η rem_val‖ ≤ ‖K η‖ * (M₂ * (C + 1) ^ 2 * ‖h‖ ^ 2) :=
              ((K η).le_opNorm rem_val).trans (mul_le_mul_of_nonneg_left hrem_bd (norm_nonneg _))
          _ = (‖K η‖ * M₂ * (C + 1) ^ 2 * ‖h‖) * ‖h‖ := by ring
          _ ≤ ((‖K η‖ * M₂ * (C + 1) ^ 2 + 1) * r_rem) * ‖h‖ := by
              gcongr; nlinarith [norm_nonneg h, hball.le]
          _ = (c / 4) * ‖h‖ := by
              simp only [r_rem]
              have hpos : 0 < ‖K η‖ * M₂ * (C + 1) ^ 2 + 1 := by positivity
              field_simp [hpos.ne']
      have htri := norm_add_le
        (L₀ (p₀ + h) η - L₀ p₀ η - fderiv ℝ (fun p => L₀ p η) p₀ h)
        (K η rem_val)
      linarith
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun p hp => (hderiv p hp).differentiableAt.differentiableWithinAt,
      by simp, hWf_smooth.congr fun p hp => (hderiv p hp).fderiv⟩

end FoldExit.Geometry
