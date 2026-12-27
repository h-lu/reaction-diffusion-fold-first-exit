module

public import Statement
public import Solution.Geometry.NonlinearScale
public import Solution.Canard.I41Flow
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! # `ScaleSmoothOn` Combinators & Smooth `X`-Cutoff

Provides reusable combinators for `ScaleSmoothOn` (`zero`, `const`, `add`,
`comp_clm_left`, `bilinear`, `of_open_cover`, `comp_scalar`,
`scaleSmoothOn_nemytskii`, `scaleSmoothOn_id_ball`) and the smooth radial
cutoff `cutoffX R u = cutoffBump (inner ℝ u u / R ^ 2)` on `X`.
-/

noncomputable section
open Filter Topology Set
open scoped Classical ContDiff

namespace FoldExit.Geometry

/-! ### 1. `ScaleSmoothOn` combinators -/

theorem ScaleSmoothOn.zero {Z W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set Z} (hS : IsOpen S) : ∀ m : ℕ, ScaleSmoothOn m S (fun _ : Z => (0 : W))
  | 0 => ⟨contDiffOn_const, ⟨0, le_rfl, fun _ _ => by simp⟩,
      ⟨0, le_rfl, fun _ _ => by simp [fderiv_const_apply]⟩⟩
  | m + 1 =>
    ⟨contDiffOn_const, ⟨0, le_rfl, fun _ _ => by simp⟩,
      ⟨0, le_rfl, fun _ _ => by simp [fderiv_const_apply]⟩,
      ⟨0, le_rfl, fun z _ => by
        rw [show fderiv ℝ (fun _ : Z => (0 : W)) = fun _ => 0 from funext fun _ => fderiv_const_apply 0]
        change ‖fderiv ℝ (fun _ : Z => (0 : Z →L[ℝ] W)) z‖ ≤ 0
        rw [fderiv_const_apply]; exact norm_zero (E := Z →L[ℝ] (Z →L[ℝ] W)).le⟩,
      (ScaleSmoothOn.zero hS m).congr hS fun _ _ => by simp [fderiv_const_apply]⟩

theorem ScaleSmoothOn.const {Z W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set Z} (hS : IsOpen S) (c : W) : ∀ m : ℕ, ScaleSmoothOn m S (fun _ : Z => c)
  | 0 => ⟨contDiffOn_const, ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩,
      ⟨0, le_rfl, fun _ _ => by simp [fderiv_const_apply]⟩⟩
  | m + 1 =>
    ⟨contDiffOn_const, ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩,
      ⟨0, le_rfl, fun _ _ => by simp [fderiv_const_apply]⟩,
      ⟨0, le_rfl, fun z _ => by
        rw [show fderiv ℝ (fun _ : Z => c) = fun _ => 0 from funext fun _ => fderiv_const_apply c]
        change ‖fderiv ℝ (fun _ : Z => (0 : Z →L[ℝ] W)) z‖ ≤ 0
        rw [fderiv_const_apply]; exact norm_zero (E := Z →L[ℝ] (Z →L[ℝ] W)).le⟩,
      (ScaleSmoothOn.zero hS m).congr hS fun _ _ => by simp [fderiv_const_apply]⟩

theorem ScaleSmoothOn.add {Z W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set Z} (hS : IsOpen S) :
    ∀ {m : ℕ} {f g : Z → W},
      ScaleSmoothOn m S f → ScaleSmoothOn m S g → ScaleSmoothOn m S (fun z => f z + g z)
  | 0, f, g, hf, hg => by
    obtain ⟨Mf0, hMf0, hf0⟩ := hf.of_zero_bound
    obtain ⟨Mg0, hMg0, hg0⟩ := hg.of_zero_bound
    obtain ⟨Mf1, hMf1, hf1⟩ := hf.fderiv_bound
    obtain ⟨Mg1, hMg1, hg1⟩ := hg.fderiv_bound
    refine ⟨hf.1.add hg.1, ⟨Mf0 + Mg0, by linarith, fun z hz =>
      (norm_add_le _ _).trans (add_le_add (hf0 z hz) (hg0 z hz))⟩,
      ⟨Mf1 + Mg1, by linarith, fun z hz => ?_⟩⟩
    have hdf := (hf.1.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
    have hdg := (hg.1.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
    rw [fderiv_fun_add hdf hdg]
    exact (norm_add_le _ _).trans (add_le_add (hf1 z hz) (hg1 z hz))
  | m + 1, f, g, hf, hg => by
    have hfd_eq : ∀ z ∈ S, fderiv ℝ (fun x => f x + g x) z = fderiv ℝ f z + fderiv ℝ g z := fun z hz =>
      fderiv_fun_add
        ((hf.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz))
        ((hg.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz))
    have hfd_sm : ScaleSmoothOn m S (fderiv ℝ (fun x => f x + g x)) :=
      (ScaleSmoothOn.add hS hf.2.2.2.2 hg.2.2.2.2).congr hS fun z hz => (hfd_eq z hz).symm
    obtain ⟨Mf0, hMf0, hf0⟩ := hf.of_zero_bound
    obtain ⟨Mg0, hMg0, hg0⟩ := hg.of_zero_bound
    obtain ⟨M1, hM1, h1⟩ := hfd_sm.of_zero_bound
    obtain ⟨M2, hM2, h2⟩ := hfd_sm.fderiv_bound
    exact ⟨hf.1.add hg.1,
      ⟨Mf0 + Mg0, by linarith, fun z hz => (norm_add_le _ _).trans (add_le_add (hf0 z hz) (hg0 z hz))⟩,
      ⟨M1, hM1, h1⟩, ⟨M2, hM2, h2⟩, hfd_sm⟩

theorem ScaleSmoothOn.comp_clm_left {Y Z W : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Y →L[ℝ] Z) {SY : Set Y} {SZ : Set Z} (hSY : IsOpen SY) (hSZ : IsOpen SZ)
    (hmaps : ∀ y ∈ SY, L y ∈ SZ) :
    ∀ {m : ℕ} {f : Z → W}, ScaleSmoothOn m SZ f → ScaleSmoothOn m SY (fun y => f (L y))
  | 0, f, hf => by
    obtain ⟨M0, hM0, h0⟩ := hf.of_zero_bound
    obtain ⟨M1, hM1, h1⟩ := hf.fderiv_bound
    refine ⟨hf.1.comp (L.contDiff.of_le le_top).contDiffOn hmaps,
      ⟨M0, hM0, fun y hy => h0 (L y) (hmaps y hy)⟩,
      ⟨M1 * ‖L‖, by positivity, fun y hy => ?_⟩⟩
    have hd := (hf.1.differentiableOn one_ne_zero (L y) (hmaps y hy)).differentiableAt
      (hSZ.mem_nhds (hmaps y hy))
    rw [show fderiv ℝ (fun x => f (L x)) y = (fderiv ℝ f (L y)).comp L from
      (hd.hasFDerivAt.comp y L.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h1 (L y) (hmaps y hy)) (norm_nonneg L))
  | m + 1, f, hf => by
    let postL : (Z →L[ℝ] W) →L[ℝ] (Y →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ Y Z W).flip L
    have hfd_eq : ∀ y ∈ SY, fderiv ℝ (fun x => f (L x)) y = postL (fderiv ℝ f (L y)) := fun y hy => by
      have hd := (hf.contDiffOn_one.differentiableOn one_ne_zero (L y) (hmaps y hy)).differentiableAt
        (hSZ.mem_nhds (hmaps y hy))
      exact (hd.hasFDerivAt.comp y L.hasFDerivAt).fderiv
    have hfd_sm : ScaleSmoothOn m SY (fderiv ℝ (fun x => f (L x))) :=
      ((ScaleSmoothOn.comp_clm_left L hSY hSZ hmaps hf.2.2.2.2).comp_clm_right hSY postL).congr
        hSY fun y hy => (hfd_eq y hy).symm
    obtain ⟨M0, hM0, h0⟩ := hf.of_zero_bound
    obtain ⟨M1, hM1, h1⟩ := hfd_sm.of_zero_bound
    obtain ⟨M2, hM2, h2⟩ := hfd_sm.fderiv_bound
    exact ⟨hf.1.comp (L.contDiff.of_le le_top).contDiffOn hmaps,
      ⟨M0, hM0, fun y hy => h0 (L y) (hmaps y hy)⟩, ⟨M1, hM1, h1⟩, ⟨M2, hM2, h2⟩, hfd_sm⟩

theorem ScaleSmoothOn.bilinear {Z W₁ W₂ W₃ : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    {S : Set Z} (hS : IsOpen S) :
    ∀ {m : ℕ} (B : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {f : Z → W₁} {g : Z → W₂},
      ScaleSmoothOn m S f → ScaleSmoothOn m S g → ScaleSmoothOn m S (fun z => B (f z) (g z))
  | 0, B, f, g, hf, hg => by
    obtain ⟨Mf0, hMf0, hf0⟩ := hf.of_zero_bound
    obtain ⟨Mg0, hMg0, hg0⟩ := hg.of_zero_bound
    obtain ⟨Mf1, hMf1, hf1⟩ := hf.fderiv_bound
    obtain ⟨Mg1, hMg1, hg1⟩ := hg.fderiv_bound
    have hcd : ContDiffOn ℝ 1 (fun z => B (f z) (g z)) S :=
      (B.isBoundedBilinearMap.contDiff.of_le le_top).comp_contDiffOn (hf.1.prodMk hg.1)
    refine ⟨hcd, ⟨‖B‖ * Mf0 * Mg0, by positivity, fun z hz => ?_⟩,
      ⟨‖B‖ * (Mf0 * Mg1 + Mg0 * Mf1), by positivity, fun z hz => ?_⟩⟩
    · calc ‖B (f z) (g z)‖ ≤ ‖B (f z)‖ * ‖g z‖ := (B (f z)).le_opNorm (g z)
        _ ≤ (‖B‖ * ‖f z‖) * ‖g z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm (f z)) (norm_nonneg _)
        _ ≤ (‖B‖ * Mf0) * Mg0 := by gcongr; exact hf0 z hz; exact hg0 z hz
    · have hdf := (hf.1.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
      have hdg := (hg.1.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
      have hd : HasFDerivAt (fun x => B (f x) (g x))
          ((B (f z)).comp (fderiv ℝ g z) + (B.flip (g z)).comp (fderiv ℝ f z)) z := by
        have hcomp := (B.isBoundedBilinearMap.hasFDerivAt (f z, g z)).comp z
          (hdf.hasFDerivAt.prodMk hdg.hasFDerivAt)
        refine hcomp.congr_fderiv ?_
        ext v; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      rw [hd.fderiv]
      have h1 : ‖(B (f z)).comp (fderiv ℝ g z)‖ ≤ ‖B‖ * Mf0 * Mg1 := by
        calc _ ≤ ‖B (f z)‖ * ‖fderiv ℝ g z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖B‖ * ‖f z‖) * ‖fderiv ℝ g z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
          _ ≤ (‖B‖ * Mf0) * Mg1 := by gcongr; exact hf0 z hz; exact hg1 z hz
      have h2 : ‖(B.flip (g z)).comp (fderiv ℝ f z)‖ ≤ ‖B‖ * Mg0 * Mf1 := by
        calc _ ≤ ‖B.flip (g z)‖ * ‖fderiv ℝ f z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖B.flip‖ * ‖g z‖) * ‖fderiv ℝ f z‖ := mul_le_mul_of_nonneg_right (B.flip.le_opNorm _) (norm_nonneg _)
          _ = (‖B‖ * ‖g z‖) * ‖fderiv ℝ f z‖ := by rw [ContinuousLinearMap.opNorm_flip]
          _ ≤ (‖B‖ * Mg0) * Mf1 := by gcongr; exact hg0 z hz; exact hf1 z hz
      exact (norm_add_le _ _).trans (by linarith)
  | m + 1, B, f, g, hf, hg => by
    let B1 : W₁ →L[ℝ] (Z →L[ℝ] W₂) →L[ℝ] (Z →L[ℝ] W₃) :=
      (ContinuousLinearMap.compL ℝ Z W₂ W₃).comp B
    let B2 : W₂ →L[ℝ] (Z →L[ℝ] W₁) →L[ℝ] (Z →L[ℝ] W₃) :=
      (ContinuousLinearMap.compL ℝ Z W₁ W₃).comp B.flip
    have hfd_eq : ∀ z ∈ S,
        fderiv ℝ (fun x => B (f x) (g x)) z =
          B1 (f z) (fderiv ℝ g z) + B2 (g z) (fderiv ℝ f z) := fun z hz => by
      have hdf := (hf.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
      have hdg := (hg.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
      have hd : HasFDerivAt (fun x => B (f x) (g x))
          ((B (f z)).comp (fderiv ℝ g z) + (B.flip (g z)).comp (fderiv ℝ f z)) z := by
        have hcomp := (B.isBoundedBilinearMap.hasFDerivAt (f z, g z)).comp z
          (hdf.hasFDerivAt.prodMk hdg.hasFDerivAt)
        refine hcomp.congr_fderiv ?_
        ext v; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      exact hd.fderiv
    have hfd_sm : ScaleSmoothOn m S (fderiv ℝ (fun x => B (f x) (g x))) :=
      (ScaleSmoothOn.add hS
        (ScaleSmoothOn.bilinear hS B1 hf.of_succ hg.2.2.2.2)
        (ScaleSmoothOn.bilinear hS B2 hg.of_succ hf.2.2.2.2)).congr hS fun z hz => (hfd_eq z hz).symm
    obtain ⟨Mf0, hMf0, hf0⟩ := hf.of_zero_bound
    obtain ⟨Mg0, hMg0, hg0⟩ := hg.of_zero_bound
    obtain ⟨M1, hM1, h1⟩ := hfd_sm.of_zero_bound
    obtain ⟨M2, hM2, h2⟩ := hfd_sm.fderiv_bound
    have hcd : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (fun z => B (f z) (g z)) S :=
      (B.isBoundedBilinearMap.contDiff.of_le le_top).comp_contDiffOn (hf.1.prodMk hg.1)
    exact ⟨hcd, ⟨‖B‖ * Mf0 * Mg0, by positivity, fun z hz =>
      ((B (f z)).le_opNorm (g z)).trans
        ((mul_le_mul_of_nonneg_right (B.le_opNorm (f z)) (norm_nonneg _)).trans
          (by gcongr; exact hf0 z hz; exact hg0 z hz))⟩,
      ⟨M1, hM1, h1⟩, ⟨M2, hM2, h2⟩, hfd_sm⟩

theorem ScaleSmoothOn.of_open_cover {Z W : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S₁ S₂ : Set Z} (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) :
    ∀ {m : ℕ} {f : Z → W},
      ScaleSmoothOn m S₁ f → ScaleSmoothOn m S₂ f → ScaleSmoothOn m (S₁ ∪ S₂) f
  | 0, f, h1, h2 => by
    obtain ⟨M10, hM10, hb10⟩ := h1.of_zero_bound
    obtain ⟨M20, hM20, hb20⟩ := h2.of_zero_bound
    obtain ⟨M11, hM11, hb11⟩ := h1.fderiv_bound
    obtain ⟨M21, hM21, hb21⟩ := h2.fderiv_bound
    have hcd : ContDiffOn ℝ 1 f (S₁ ∪ S₂) := fun z hz => by
      rcases hz with h | h
      · exact (h1.1.contDiffAt (hS₁.mem_nhds h)).contDiffWithinAt
      · exact (h2.1.contDiffAt (hS₂.mem_nhds h)).contDiffWithinAt
    exact ⟨hcd, ⟨max M10 M20, le_max_of_le_left hM10, fun z hz =>
        hz.elim (fun h => (hb10 z h).trans (le_max_left _ _)) (fun h => (hb20 z h).trans (le_max_right _ _))⟩,
      ⟨max M11 M21, le_max_of_le_left hM11, fun z hz =>
        hz.elim (fun h => (hb11 z h).trans (le_max_left _ _)) (fun h => (hb21 z h).trans (le_max_right _ _))⟩⟩
  | m + 1, f, h1, h2 => by
    have hcd : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f (S₁ ∪ S₂) := fun z hz => by
      rcases hz with h | h
      · exact (h1.1.contDiffAt (hS₁.mem_nhds h)).contDiffWithinAt
      · exact (h2.1.contDiffAt (hS₂.mem_nhds h)).contDiffWithinAt
    obtain ⟨M10, hM10, hb10⟩ := h1.of_zero_bound
    obtain ⟨M20, hM20, hb20⟩ := h2.of_zero_bound
    obtain ⟨M11, hM11, hb11⟩ := h1.fderiv_bound
    obtain ⟨M21, hM21, hb21⟩ := h2.fderiv_bound
    obtain ⟨M12, hM12, hb12⟩ := h1.2.2.2.1
    obtain ⟨M22, hM22, hb22⟩ := h2.2.2.2.1
    exact ⟨hcd,
      ⟨max M10 M20, le_max_of_le_left hM10, fun z hz =>
        hz.elim (fun h => (hb10 z h).trans (le_max_left _ _)) (fun h => (hb20 z h).trans (le_max_right _ _))⟩,
      ⟨max M11 M21, le_max_of_le_left hM11, fun z hz =>
        hz.elim (fun h => (hb11 z h).trans (le_max_left _ _)) (fun h => (hb21 z h).trans (le_max_right _ _))⟩,
      ⟨max M12 M22, le_max_of_le_left hM12, fun z hz =>
        hz.elim (fun h => (hb12 z h).trans (le_max_left _ _)) (fun h => (hb22 z h).trans (le_max_right _ _))⟩,
      ScaleSmoothOn.of_open_cover hS₁ hS₂ h1.2.2.2.2 h2.2.2.2.2⟩

theorem ScaleSmoothOn.comp_scalar {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} (hS : IsOpen S) :
    ∀ {m : ℕ} {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
      (∀ j ≤ m + 1, ∃ M ≥ (0 : ℝ), ∀ t : ℝ, |iteratedDeriv j φ t| ≤ M) →
      ∀ {g : Z → ℝ}, ScaleSmoothOn m S g → ScaleSmoothOn m S (fun z => φ (g z))
  | 0, φ, hφ, hφ_bd, g, hg => by
    obtain ⟨_, _, _⟩ := hg.of_zero_bound
    obtain ⟨Mg1, hMg1, hg1⟩ := hg.fderiv_bound
    obtain ⟨Mφ0, hMφ0, h0⟩ := hφ_bd 0 (by omega)
    obtain ⟨Mφ1, hMφ1, h1⟩ := hφ_bd 1 (by omega)
    refine ⟨(hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn hg.1,
      ⟨Mφ0, hMφ0, fun z _ => by simpa [iteratedDeriv_zero] using h0 (g z)⟩,
      ⟨Mφ1 * Mg1, by positivity, fun z hz => ?_⟩⟩
    have hdφ : HasDerivAt φ (deriv φ (g z)) (g z) := (hφ.differentiable (by simp) _).hasDerivAt
    have hdg : DifferentiableAt ℝ g z :=
      (hg.1.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
    rw [show fderiv ℝ (fun x => φ (g x)) z = deriv φ (g z) • fderiv ℝ g z from
      (hdφ.comp_hasFDerivAt z hdg.hasFDerivAt).fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [iteratedDeriv_one] using h1 (g z)) (hg1 z hz)
      (norm_nonneg _) hMφ1
  | m + 1, φ, hφ, hφ_bd, g, hg => by
    have hdφ_cd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have hdφ_bd : ∀ j ≤ m + 1, ∃ M ≥ (0 : ℝ), ∀ t : ℝ, |iteratedDeriv j (deriv φ) t| ≤ M := by
      intro j hj
      obtain ⟨M, hM, h⟩ := hφ_bd (j + 1) (by omega)
      exact ⟨M, hM, fun t => by simpa [iteratedDeriv_succ'] using h t⟩
    have hcomp_d : ScaleSmoothOn m S (fun z => deriv φ (g z)) :=
      ScaleSmoothOn.comp_scalar hS hdφ_cd hdφ_bd hg.of_succ
    have hfd_eq : ∀ z ∈ S, fderiv ℝ (fun x => φ (g x)) z = deriv φ (g z) • fderiv ℝ g z := fun z hz => by
      have hdφ : HasDerivAt φ (deriv φ (g z)) (g z) := (hφ.differentiable (by simp) _).hasDerivAt
      have hdg := (hg.contDiffOn_one.differentiableOn one_ne_zero z hz).differentiableAt (hS.mem_nhds hz)
      exact (hdφ.comp_hasFDerivAt z hdg.hasFDerivAt).fderiv
    let smulBil : ℝ →L[ℝ] (Z →L[ℝ] ℝ) →L[ℝ] (Z →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hfd_sm : ScaleSmoothOn m S (fderiv ℝ (fun x => φ (g x))) :=
      (ScaleSmoothOn.bilinear hS smulBil hcomp_d hg.2.2.2.2).congr hS fun z hz => (hfd_eq z hz).symm
    obtain ⟨Mφ0, hMφ0, h0⟩ := hφ_bd 0 (by omega)
    obtain ⟨M1, hM1, h1⟩ := hfd_sm.of_zero_bound
    obtain ⟨M2, hM2, h2⟩ := hfd_sm.fderiv_bound
    exact ⟨(hφ.of_le (by simp : ((m + 2 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn hg.1,
      ⟨Mφ0, hMφ0, fun z _ => by simpa [iteratedDeriv_zero] using h0 (g z)⟩,
      ⟨M1, hM1, h1⟩, ⟨M2, hM2, h2⟩, hfd_sm⟩

/-- `ScaleSmoothOn m S` for `I41.nemytskiiMap f` when `f` is `C^{m+1}` on an open neighborhood
of a compact set `C` containing all `(lam, u t)` for `(lam, u) ∈ S`. -/
theorem scaleSmoothOn_nemytskii {K Λ E : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {U : Set (Λ × E)} (_hU : IsOpen U) {C : Set (Λ × E)} (_hC : IsCompact C) (_hCU : C ⊆ U)
      {f : Λ × E → F} (_hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f U)
      {S : Set (Λ × C(K, E))} (_hS : IsOpen S)
      (_hmaps : ∀ p ∈ S, ∀ t : K, (p.1, p.2 t) ∈ C),
      ScaleSmoothOn m S (I41.nemytskiiMap f)
  | 0, F, _, _, U, hU, C, hC, hCU, f, hf, S, hS, hmaps => by
    have hcd : ContDiffOn ℝ 1 (I41.nemytskiiMap f) S := fun p hp => by
      have hfc : ∀ t : K, ContDiffAt ℝ (1 : ℕ) f (p.1, p.2 t) := fun t => by
        simpa using hf.contDiffAt (hU.mem_nhds (hCU (hmaps p hp t)))
      have hev : ∀ᶠ q in 𝓝 p, ∀ t : K, I41.nemytskiiMap f q t = f (q.1, q.2 t) :=
        I41.nemytskiiMap_eventuallyEq_of_continuous fun t =>
          ⟨U, hU.mem_nhds (hCU (hmaps p hp t)), hf.continuousOn⟩
      exact (I41.contDiffAt_nemytskii_nat 1 (I41.nemytskiiMap f) f p.1 p.2 hfc hev).contDiffWithinAt
    obtain ⟨M0, hM0⟩ := (hC.image_of_continuousOn (hf.continuousOn.mono hCU)).isBounded.exists_norm_le
    have hf1_c : ContinuousOn (fderiv ℝ f) U := (hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
    obtain ⟨M1, hM1⟩ := (hC.image_of_continuousOn (hf1_c.mono hCU)).isBounded.exists_norm_le
    have h0 : ∀ p ∈ S, ‖I41.nemytskiiMap f p‖ ≤ max M0 0 := fun p hp => by
      have hc : Continuous (fun t : K => f (p.1, p.2 t)) :=
        hf.continuousOn.comp_continuous (continuous_const.prodMk p.2.continuous) fun t => hCU (hmaps p hp t)
      refine (ContinuousMap.norm_le _ (le_max_right M0 0)).mpr fun t => ?_
      have hev : I41.nemytskiiMap f p t = f (p.1, p.2 t) := by
        simp only [I41.nemytskiiMap, dite_eq_left hc, ContinuousMap.coe_mk]
      rw [hev]
      exact (hM0 _ (⟨(p.1, p.2 t), hmaps p hp t, rfl⟩ : f (p.1, p.2 t) ∈ f '' C)).trans (le_max_left _ _)
    have h1 : ∀ p ∈ S, ‖fderiv ℝ (I41.nemytskiiMap f) p‖ ≤ max M1 0 := fun p hp => by
      have hfc : ∀ t : K, ContDiffAt ℝ 1 f (p.1, p.2 t) := fun t => by
        simpa using hf.contDiffAt (hU.mem_nhds (hCU (hmaps p hp t)))
      have hev : ∀ᶠ q in 𝓝 p, ∀ t : K, I41.nemytskiiMap f q t = f (q.1, q.2 t) :=
        I41.nemytskiiMap_eventuallyEq_of_continuous fun t =>
          ⟨U, hU.mem_nhds (hCU (hmaps p hp t)), hf.continuousOn⟩
      rw [(I41.hasFDerivAt_nemytskii hfc hev).fderiv]
      have hc1 : Continuous (fun t : K => fderiv ℝ f (p.1, p.2 t)) :=
        hf1_c.comp_continuous (continuous_const.prodMk p.2.continuous) fun t => hCU (hmaps p hp t)
      have hnm : ‖I41.nemytskiiMap (fderiv ℝ f) p‖ ≤ max M1 0 := by
        refine (ContinuousMap.norm_le _ (le_max_right M1 0)).mpr fun t => ?_
        have hev : I41.nemytskiiMap (fderiv ℝ f) p t = fderiv ℝ f (p.1, p.2 t) := by
          simp only [I41.nemytskiiMap, dite_eq_left hc1, ContinuousMap.coe_mk]
        rw [hev]
        exact (hM1 _ (⟨(p.1, p.2 t), hmaps p hp t, rfl⟩ : fderiv ℝ f (p.1, p.2 t) ∈ fderiv ℝ f '' C)).trans (le_max_left _ _)
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right M1 0) fun q => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (le_max_right M1 0) (norm_nonneg q))).mpr fun t => ?_
      rw [I41.applyProdL_apply, I41.applyProdCLM_apply]
      have hq : ‖(q.1, q.2 t)‖ ≤ ‖q‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (le_max_left _ _) ((q.2.norm_coe_le_norm t).trans (le_max_right _ _))
      exact ((I41.nemytskiiMap (fderiv ℝ f) p t).le_opNorm _).trans
        (mul_le_mul ((ContinuousMap.norm_coe_le_norm _ t).trans hnm) hq (norm_nonneg _) (le_max_right _ _))
    exact ⟨hcd, ⟨max M0 0, le_max_right _ _, h0⟩, ⟨max M1 0, le_max_right _ _, h1⟩⟩
  | m + 1, F, _, _, U, hU, C, hC, hCU, f, hf, S, hS, hmaps => by
    have hcd : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (I41.nemytskiiMap f) S := fun p hp => by
      have hfc : ∀ t : K, ContDiffAt ℝ (m + 2 : ℕ) f (p.1, p.2 t) := fun t => by
        exact (hf.contDiffAt (hU.mem_nhds (hCU (hmaps p hp t)))).of_le (by norm_cast)
      have hev : ∀ᶠ q in 𝓝 p, ∀ t : K, I41.nemytskiiMap f q t = f (q.1, q.2 t) :=
        I41.nemytskiiMap_eventuallyEq_of_continuous fun t =>
          ⟨U, hU.mem_nhds (hCU (hmaps p hp t)), hf.continuousOn⟩
      exact (I41.contDiffAt_nemytskii_nat (m + 2) (I41.nemytskiiMap f) f p.1 p.2 hfc hev).contDiffWithinAt
    have hfd_f_cd : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by norm_cast)
    have hfd_nem : ScaleSmoothOn m S (I41.nemytskiiMap (fderiv ℝ f)) :=
      scaleSmoothOn_nemytskii m hU hC hCU hfd_f_cd hS hmaps
    have hfd_eq : ∀ p ∈ S,
        fderiv ℝ (I41.nemytskiiMap f) p = I41.applyProdL K Λ E F (I41.nemytskiiMap (fderiv ℝ f) p) :=
      fun p hp => by
        have hfc : ∀ t : K, ContDiffAt ℝ 1 f (p.1, p.2 t) := fun t =>
          (hf.contDiffAt (hU.mem_nhds (hCU (hmaps p hp t)))).of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
        have hev : ∀ᶠ q in 𝓝 p, ∀ t : K, I41.nemytskiiMap f q t = f (q.1, q.2 t) :=
          I41.nemytskiiMap_eventuallyEq_of_continuous fun t =>
            ⟨U, hU.mem_nhds (hCU (hmaps p hp t)), hf.continuousOn⟩
        exact (I41.hasFDerivAt_nemytskii hfc hev).fderiv
    have hcomp : ScaleSmoothOn m S (I41.applyProdL K Λ E F ∘ I41.nemytskiiMap (fderiv ℝ f)) :=
      ScaleSmoothOn.comp_clm_right hS (I41.applyProdL K Λ E F) hfd_nem
    have hfd_sm : ScaleSmoothOn m S (fderiv ℝ (I41.nemytskiiMap f)) :=
      ScaleSmoothOn.congr hS (fun p hp => (hfd_eq p hp).symm) hcomp
    obtain ⟨M0, hM0⟩ := (hC.image_of_continuousOn (hf.continuousOn.mono hCU)).isBounded.exists_norm_le
    have h0 : ∀ p ∈ S, ‖I41.nemytskiiMap f p‖ ≤ max M0 0 := fun p hp => by
      have hc : Continuous (fun t : K => f (p.1, p.2 t)) :=
        hf.continuousOn.comp_continuous (continuous_const.prodMk p.2.continuous) fun t => hCU (hmaps p hp t)
      refine (ContinuousMap.norm_le _ (le_max_right M0 0)).mpr fun t => ?_
      have hev : I41.nemytskiiMap f p t = f (p.1, p.2 t) := by
        simp only [I41.nemytskiiMap, dite_eq_left hc, ContinuousMap.coe_mk]
      rw [hev]
      exact (hM0 _ (⟨(p.1, p.2 t), hmaps p hp t, rfl⟩ : f (p.1, p.2 t) ∈ f '' C)).trans (le_max_left _ _)
    obtain ⟨M1, hM1, h1⟩ := hfd_sm.of_zero_bound
    obtain ⟨M2, hM2, h2⟩ := hfd_sm.fderiv_bound
    exact ⟨hcd, ⟨max M0 0, le_max_right _ _, h0⟩, ⟨M1, hM1, h1⟩, ⟨M2, hM2, h2⟩, hfd_sm⟩

theorem scaleSmoothOn_id_ball {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : ℝ} (hR : 0 ≤ R) : ∀ m : ℕ, ScaleSmoothOn m (Metric.ball (0 : Z) R) (id : Z → Z)
  | 0 => ⟨contDiffOn_id, ⟨R, hR, fun z hz => (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le⟩,
      ⟨1, zero_le_one, fun z _ => by
        rw [show fderiv ℝ (id : Z → Z) z = ContinuousLinearMap.id ℝ Z from fderiv_fun_id]
        exact ContinuousLinearMap.norm_id_le⟩⟩
  | m + 1 =>
    ⟨contDiffOn_id, ⟨R, hR, fun z hz => (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le⟩,
      ⟨1, zero_le_one, fun z _ => by
        rw [show fderiv ℝ (id : Z → Z) z = ContinuousLinearMap.id ℝ Z from fderiv_fun_id]
        exact ContinuousLinearMap.norm_id_le⟩,
      ⟨0, le_rfl, fun z _ => by
        rw [show fderiv ℝ (id : Z → Z) = fun _ => ContinuousLinearMap.id ℝ Z from
          funext fun _ => fderiv_fun_id]
        simp [fderiv_const_apply]⟩,
      (ScaleSmoothOn.const Metric.isOpen_ball (ContinuousLinearMap.id ℝ Z) m).congr Metric.isOpen_ball
        fun _ _ => fderiv_fun_id.symm⟩

/-! ### 2. Smooth radial cutoff on `X` -/

def cutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 4, one_pos, by norm_num⟩

def cutoffX (R : ℝ) (u : X) : ℝ := cutoffBump (inner ℝ u u / R ^ 2)

theorem cutoffX_eq_one_of_le {R : ℝ} (hR : 0 < R) {u : X} (hu : ‖u‖ ≤ R) :
    cutoffX R u = 1 := by
  refine cutoffBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, real_inner_self_eq_norm_sq,
    abs_of_nonneg (by positivity)]
  change ‖u‖ ^ 2 / R ^ 2 ≤ 1
  rw [div_le_one (sq_pos_of_pos hR)]
  exact pow_le_pow_left₀ (norm_nonneg u) hu 2

theorem cutoffX_eq_zero_of_ge {R : ℝ} (hR : 0 < R) {u : X} (hu : 2 * R ≤ ‖u‖) :
    cutoffX R u = 0 := by
  refine cutoffBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
  change (4 : ℝ) ≤ ‖u‖ ^ 2 / R ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  have := pow_le_pow_left₀ (by positivity) hu 2
  linarith

theorem cutoffX_nonneg (R : ℝ) (u : X) : 0 ≤ cutoffX R u := cutoffBump.nonneg
theorem cutoffX_le_one (R : ℝ) (u : X) : cutoffX R u ≤ 1 := cutoffBump.le_one

theorem cutoffBump_iteratedDeriv_bound (j : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ t : ℝ, |iteratedDeriv j cutoffBump t| ≤ M := by
  have hcd : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff
  have hcont : Continuous (iteratedDeriv j cutoffBump) :=
    (hcd.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)).continuous_iteratedDeriv j le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).image hcont).isBounded.exists_norm_le
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-5 : ℝ) 5
  · exact (hM _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · have hzero_ev : (cutoffBump : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      have hout : 4 < |t| := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds hout)] with s hs
      exact cutoffBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs.le)
    rw [hzero_ev.iteratedDeriv_eq]
    simp

theorem scaleSmoothOn_cutoffX {R R' : ℝ} (_hR : 0 < R) (hR' : 0 ≤ R') (m : ℕ) :
    ScaleSmoothOn m (Metric.ball (0 : X) R') (cutoffX R) := by
  have hid := scaleSmoothOn_id_ball (Z := X) hR' m
  let qBil : X →L[ℝ] X →L[ℝ] ℝ := (R ^ 2)⁻¹ • innerSL ℝ
  have hq : ScaleSmoothOn m (Metric.ball (0 : X) R') (fun u : X => inner ℝ u u / R ^ 2) := by
    have := ScaleSmoothOn.bilinear Metric.isOpen_ball qBil hid hid
    refine this.congr Metric.isOpen_ball fun u _ => ?_
    change ((R ^ 2)⁻¹ • innerSL ℝ) u u = inner ℝ u u / R ^ 2
    simp [div_eq_inv_mul]
  exact ScaleSmoothOn.comp_scalar Metric.isOpen_ball cutoffBump.contDiff
    (fun j _ => cutoffBump_iteratedDeriv_bound j) hq

end FoldExit.Geometry
