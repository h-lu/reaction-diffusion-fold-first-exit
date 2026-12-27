module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.Geometry.CutoffNemytskii
public import Solution.Geometry.LyapunovPerron
public import Solution.Geometry.Graph
import all Mathlib.Basic.Real.Basic

public section

/-! # Rank-Uniform Center-Unstable Graph Invariance & Contraction (Lemma 3.1, Part II)

Proves:
- `histFix_shift`: time-shift invariance of weighted backward histories on `t₀ ≤ 0`
- `invariantAt_graphChart`: `invariantAt p n g a v` for `|a| < gp.A_g, ‖v‖ < gp.V_g`
- `gronwall_exp_le`: clean global-clamp exponential Grönwall inequality on `Icc 0 T`
- `norm_transverse_mild_le`: transverse contraction at rate `μ p 1 / 2` for frozen `v`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff BoundedContinuousFunction

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

private lemma continuousAt_F_uv {p : Model} (hL : 0 < p.L) (n : ℕ) {u v : X} (hs : safe p 0 u v) :
    ContinuousAt (fun z : X × X => F p n 0 z.1 z.2) (u, v) :=
  ((contDiffAt_F hL n hs).comp (u, v)
    ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_fst.prodMk contDiffAt_snd))).continuousAt

/-! ### 1. Global-clamp FTC helper (avoids `FTCFilter` on `Icc`) -/

lemma hasDerivWithinAt_integral_Icc {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => ∫ s in a..r, φ s) (φ t) (Icc a b) t := by
  let clamp : ℝ → ℝ := fun r => max a (min r b)
  let φe : ℝ → ℝ := fun r => φ (clamp r)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc a b := fun r =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_eq : ∀ r ∈ Icc a b, clamp r = r := fun r hr => by
    simp [clamp, min_eq_left hr.2, max_eq_right hr.1]
  have hφe_cont : Continuous φe :=
    hcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem
  have hftc : HasDerivAt (fun r => ∫ s in a..r, φe s) (φe t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφe_cont.intervalIntegrable a t)
      (hφe_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφe_cont.continuousAt
  have heq_int : ∀ r ∈ Icc a b, ∫ s in a..r, φe s = ∫ s in a..r, φ s := fun r hr =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hr.1] at hs
      change φ (clamp s) = φ s; rw [hclamp_eq s ⟨hs.1, hs.2.trans hr.2⟩]
  rw [show φe t = φ t by change φ (clamp t) = φ t; rw [hclamp_eq t ht]] at hftc
  exact hftc.hasDerivWithinAt.congr (fun r hr => (heq_int r hr).symm) (heq_int t ht).symm

lemma gronwall_exp_le {T c M : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (_hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, φ t ≤ M + c * ∫ r in (0 : ℝ)..t, φ r) :
    ∀ t ∈ Icc 0 T, φ t ≤ M * Real.exp (c * t) := by
  let ψ : ℝ → ℝ := fun t => M + c * ∫ r in (0 : ℝ)..t, φ r
  have hψ_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (c * φ t) (Icc 0 T) t := fun t ht => by
    simpa [ψ] using ((hasDerivWithinAt_integral_Icc hT hcont ht).const_mul c).const_add M
  let g : ℝ → ℝ := fun t => Real.exp (-c * t) * ψ t
  have hg_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (Real.exp (-c * t) * (c * (φ t - ψ t))) (Icc 0 T) t :=
    fun t ht => by
      have he : HasDerivWithinAt (fun x : ℝ => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) (Icc 0 T) t :=
        ((((hasDerivAt_id t).const_mul (-c)).exp).congr_deriv (by simp [mul_comm])).hasDerivWithinAt
      exact (he.mul (hψ_d t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht => (hg_d t ht).continuousWithinAt)
    (fun t ht => (hg_d t (interior_subset ht)).mono interior_subset)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (hle t (interior_subset ht)))))
  intro t ht
  have hg_le : g t ≤ M :=
    (hanti ⟨le_rfl, hT⟩ ht ht.1).trans_eq (by simp [g, ψ])
  calc φ t ≤ ψ t := hle t ht
    _ = Real.exp (c * t) * g t := by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * t) * M := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
    _ = M * Real.exp (c * t) := mul_comm _ _

/-! ### 2. Time-shift invariance on `Iic 0` -/

private lemma histFix_shift {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    let η := gp.ηmax
    let w := histFix p hL gp n (a, v) η
    let u0 := Real.exp (-η * t₀) • w ⟨t₀, mem_Iic.mpr ht₀⟩
    ∀ s : Iic (0 : ℝ),
      Real.exp (η * s.val) •
        (Real.exp (-η * (t₀ + s.val)) • w ⟨t₀ + s.val, mem_Iic.mpr (by have : s.val ≤ 0 := s.property; linarith)⟩) =
        histFix p hL gp n (u0.1, v) η s := by
  intro η w u0
  have hη := hηmax_mem gp
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : η < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let ws : Hist (ℝ × X) :=
    histMk (fun s => Real.exp (-η * t₀) • w ⟨t₀ + s.val, mem_Iic.mpr (by have : s.val ≤ 0 := s.property; linarith)⟩)
      ((continuous_const (y := Real.exp (-η * t₀))).smul (w.continuous.comp
        ((continuous_const (y := t₀) |>.add continuous_subtype_val).subtype_mk fun (s : Iic (0 : ℝ)) =>
          mem_Iic.mpr (show t₀ + s.val ≤ 0 by have : s.val ≤ 0 := s.property; linarith))))
      (Real.exp (-η * t₀) * ‖w‖) (by positivity)
      fun s => by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm w _) (Real.exp_pos _).le
  have hws_eq : ∀ s : Iic (0 : ℝ),
      ws s = Real.exp (η * s.val) •
        (Real.exp (-η * (t₀ + s.val)) • w ⟨t₀ + s.val, mem_Iic.mpr (by have : s.val ≤ 0 := s.property; linarith)⟩) :=
    fun s => by
      change Real.exp (-η * t₀) • w _ = _
      rw [smul_smul, ← Real.exp_add, show η * s.val + -η * (t₀ + s.val) = -η * t₀ by ring]
  have hfix : ws = lpInit p hL η hη0 n (u0.1, v) +
      lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (ws, (u0.1, v))) := by
    refine BoundedContinuousFunction.ext fun s => Prod.ext ?_ ?_
    · have hs_le : s.val ≤ 0 := s.property
      have h_ts := congrArg (fun x : Hist (ℝ × X) => (x ⟨t₀ + s.val, mem_Iic.mpr (by linarith)⟩).1)
        (histFix_eq hL gp n (q := (a, v)) hv hη)
      have h_t0 := congrArg (fun x : Hist (ℝ × X) => (x ⟨t₀, mem_Iic.mpr ht₀⟩).1)
        (histFix_eq hL gp n (q := (a, v)) hv hη)
      let f : Hist X := compHistP η η (histNonlin p gp n) (w, (a, v))
      let fs : Hist X := compHistP η η (histNonlin p gp n) (ws, (u0.1, v))
      have hci : ∀ x y : ℝ, IntervalIntegrable
          (fun r => Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r))) volume x y := fun x y =>
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          (avgCLM.continuous.comp (f.continuous.comp continuous_clampNeg))).intervalIntegrable x y
      have hsplit : ∫ r in (t₀ + s.val)..(0 : ℝ), Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r)) =
          (∫ r in (t₀ + s.val)..t₀, Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r))) +
          Real.exp (η * s.val) * ∫ r in t₀..(0 : ℝ), Real.exp (η * (t₀ - r)) * avg (f (clampNeg r)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hci (t₀ + s.val) t₀) (hci t₀ 0)]
        refine congrArg ((∫ r in (t₀ + s.val)..t₀, Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r))) + ·) ?_
        calc ∫ r in t₀..(0 : ℝ), Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r))
            = ∫ r in t₀..(0 : ℝ), Real.exp (η * s.val) * (Real.exp (η * (t₀ - r)) * avg (f (clampNeg r))) :=
              intervalIntegral.integral_congr fun r _ => by
                rw [← mul_assoc, ← Real.exp_add, show η * s.val + η * (t₀ - r) = η * (t₀ + s.val - r) by ring]
          _ = _ := intervalIntegral.integral_const_mul _ _
      have hsubst : ∫ r in (t₀ + s.val)..t₀, Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r)) =
          Real.exp (η * t₀) * ∫ r in s.val..(0 : ℝ), Real.exp (η * (s.val - r)) * avg (fs (clampNeg r)) := by
        have hch := intervalIntegral.integral_comp_add_left
          (f := fun r => Real.exp (η * (t₀ + s.val - r)) * avg (f (clampNeg r))) t₀ (a := s.val) (b := 0)
        simp only [add_zero] at hch
        rw [← hch, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hs_le] at hr
        have hc1 : clampNeg (t₀ + r) = ⟨t₀ + r, mem_Iic.mpr (by linarith [hr.2])⟩ :=
          Subtype.ext (clampNeg_val_of_nonpos (by linarith [hr.2]))
        have hc2 : clampNeg r = ⟨r, mem_Iic.mpr hr.2⟩ := Subtype.ext (clampNeg_val_of_nonpos hr.2)
        have hfeq : f ⟨t₀ + r, mem_Iic.mpr (by linarith [hr.2])⟩ =
            Real.exp (η * t₀) • fs ⟨r, mem_Iic.mpr hr.2⟩ := by
          have hf1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w (q := (a, v)) hv
            ⟨t₀ + r, mem_Iic.mpr (by linarith [hr.2])⟩
          have hf2 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le ws (q := (u0.1, v)) hv
            ⟨r, mem_Iic.mpr hr.2⟩
          rw [hf1, hf2, smul_smul, ← Real.exp_add]
          have hsc : Real.exp (η * (t₀ + r)) = Real.exp (η * t₀ + η * r) :=
            congrArg Real.exp (by ring)
          rw [hsc]
          refine congrArg (Real.exp (η * t₀ + η * r) • ·) ?_
          simp only [histNonlin]
          exact congrArg (fun z => cutoffNonlin p gp.R_g n (combCLM z, v)) (by
            change Real.exp (-η * (t₀ + r)) • w ⟨t₀ + r, _⟩ =
              Real.exp (-η * r) • (Real.exp (-η * t₀) • w ⟨t₀ + r, _⟩)
            rw [smul_smul, ← Real.exp_add, show -η * r + -η * t₀ = -η * (t₀ + r) by ring])
        rw [hc1, hc2, hfeq, show avg (Real.exp (η * t₀) • fs _) = Real.exp (η * t₀) * avg (fs _) by
          change avgCLM (Real.exp (η * t₀) • fs _) = _; rw [map_smul]; rfl]
        rw [show t₀ + s.val - (t₀ + r) = s.val - r by ring]; ring
      change Real.exp (-η * t₀) * (w ⟨t₀ + s.val, mem_Iic.mpr (by linarith)⟩).1 =
        Real.exp (η * s.val) * (Real.exp (-η * t₀) * (w ⟨t₀, mem_Iic.mpr ht₀⟩).1 - s.val * avg v) -
        ∫ r in s.val..(0 : ℝ), Real.exp (η * (s.val - r)) * avg (fs (clampNeg r))
      rw [h_ts, h_t0]
      simp only [FunLike.coe_add, Pi.add_apply, Prod.fst_add, lpInit_apply, lpOp_apply_fst]
      unfold lpOpFun1; dsimp only
      rw [hsplit, hsubst]
      have hpos : Real.exp (-η * t₀) * Real.exp (η * t₀) = 1 := by rw [← Real.exp_add]; simp
      have hexp1 : Real.exp (η * (t₀ + s.val)) = Real.exp (η * t₀) * Real.exp (η * s.val) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      rw [hexp1]
      set I_f : ℝ := ∫ r in t₀..(0 : ℝ), Real.exp (η * (t₀ - r)) * avg (f (clampNeg r))
      set I_fs : ℝ := ∫ r in s.val..(0 : ℝ), Real.exp (η * (s.val - r)) * avg (fs (clampNeg r))
      have hcancel : ∀ x : ℝ, Real.exp (-η * t₀) * (Real.exp (η * t₀) * x) = x := fun x => by
        rw [← mul_assoc, hpos, one_mul]
      rw [show a - (t₀ + s.val) * avg v = a - t₀ * avg v - s.val * avg v by ring]
      calc Real.exp (-η * t₀) * (Real.exp (η * t₀) * Real.exp (η * s.val) * (a - t₀ * avg v - s.val * avg v) +
              -(Real.exp (η * t₀) * I_fs + Real.exp (η * s.val) * I_f))
          = (Real.exp (-η * t₀) * (Real.exp (η * t₀) * (Real.exp (η * s.val) * (a - t₀ * avg v - s.val * avg v)))) -
            (Real.exp (-η * t₀) * (Real.exp (η * t₀) * I_fs)) -
            (Real.exp (η * s.val) * (Real.exp (-η * t₀) * I_f)) := by ring
        _ = Real.exp (η * s.val) * (a - t₀ * avg v - s.val * avg v) - I_fs -
            Real.exp (η * s.val) * (Real.exp (-η * t₀) * I_f) := by
              rw [hcancel, hcancel]
        _ = Real.exp (η * s.val) * (Real.exp (-η * t₀) * (Real.exp (η * t₀) * (a - t₀ * avg v) - I_f) - s.val * avg v) -
            I_fs := by
              rw [show Real.exp (-η * t₀) * (Real.exp (η * t₀) * (a - t₀ * avg v) - I_f) =
                (a - t₀ * avg v) - Real.exp (-η * t₀) * I_f by rw [mul_sub, hcancel]]
              ring
    · have hs_le : s.val ≤ 0 := s.property
      have h_ts := congrArg (fun x : Hist (ℝ × X) => (x ⟨t₀ + s.val, mem_Iic.mpr (by linarith)⟩).2)
        (histFix_eq hL gp n (q := (a, v)) hv hη)
      change Real.exp (-η * t₀) • (w ⟨t₀ + s.val, mem_Iic.mpr (by linarith)⟩).2 =
        Real.exp (η * s.val) • (-invLapQ p hL (proj n v)) +
        ∫ τ in Ici (0 : ℝ), Real.exp (η * τ) • heat p τ (Q (compHistP η η (histNonlin p gp n) (ws, (u0.1, v)) (clampNeg (s.val - τ))))
      rw [h_ts, FunLike.coe_add, Pi.add_apply, Prod.snd_add, lpInit_apply, lpOp_apply_snd, smul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only; rw [smul_smul, ← Real.exp_add, show -η * t₀ + η * (t₀ + s.val) = η * s.val by ring]
      · unfold lpOpFun2; rw [← integral_smul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_
        have hτ0 : 0 ≤ τ := mem_Ici.mp hτ
        have hc1 : clampNeg (t₀ + s.val - τ) = ⟨t₀ + (s.val - τ), mem_Iic.mpr (by linarith)⟩ :=
          Subtype.ext (by rw [clampNeg_val_of_nonpos (by linarith)]; ring)
        have hc2 : clampNeg (s.val - τ) = ⟨s.val - τ, mem_Iic.mpr (by linarith)⟩ :=
          Subtype.ext (clampNeg_val_of_nonpos (by linarith))
        have hw1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w (q := (a, v)) hv
          ⟨t₀ + (s.val - τ), mem_Iic.mpr (by linarith)⟩
        have hw2 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le ws (q := (u0.1, v)) hv
          ⟨s.val - τ, mem_Iic.mpr (by linarith)⟩
        rw [hc1, hc2, hw1, hw2,
          ← QCLM_eq_Q, ← QCLM_eq_Q, ← heatCLM_eq_heat p τ hτ0, ← heatCLM_eq_heat p τ hτ0,
          map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        have hsc : Real.exp (-η * t₀ + gp.ηmax * τ + η * (t₀ + (s.val - τ))) =
            Real.exp (η * τ + η * (s.val - τ)) :=
          congrArg Real.exp (by change -η * t₀ + η * τ + η * (t₀ + (s.val - τ)) = _; ring)
        rw [hsc]
        refine congrArg (Real.exp (η * τ + η * (s.val - τ)) • ·)
          (congrArg (heatCLM p τ hτ0) (congrArg QCLM ?_))
        simp only [histNonlin]
        exact congrArg (fun z => cutoffNonlin p gp.R_g n (combCLM z, v)) (by
          change Real.exp (-η * (t₀ + (s.val - τ))) • w ⟨t₀ + (s.val - τ), _⟩ =
            Real.exp (-η * (s.val - τ)) • (Real.exp (-η * t₀) • w ⟨t₀ + (s.val - τ), _⟩)
          rw [smul_smul, ← Real.exp_add, show -η * (s.val - τ) + -η * t₀ = -η * (t₀ + (s.val - τ)) by ring])
  intro s; rw [← hws_eq s, histFix_unique hL gp n (q := (u0.1, v)) hv hη hfix]

/-! ### 3. Coordinatewise derivative & `invariantAt_graphChart` -/

private lemma deriv_graphU_coord_zero {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    deriv (fun b => graphU p hL gp n b v) a 0 = 1 := by
  have hg1 := (((contDiffAt_graphU_five hL gp n a hv).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
    a ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))
  have hcomp : HasDerivAt (fun b : ℝ => (coordCLM 0) (graphU p hL gp n b v))
      ((coordCLM 0) (fderiv ℝ (fun y : ℝ × X => graphU p hL gp n y.1 y.2) (a, v) (1, 0))) a :=
    (coordCLM 0).hasFDerivAt.comp_hasDerivAt a hg1
  have heq : (fun b : ℝ => (coordCLM 0) (graphU p hL gp n b v)) = id := funext fun b =>
    avg_graphU hL gp n b hv
  rw [heq] at hcomp
  have h1 := hcomp.unique (hasDerivAt_id a)
  rw [show deriv (fun b => graphU p hL gp n b v) a = _ from hg1.deriv]; exact h1

private lemma deriv_graphFluct_coord_zero {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    deriv (fun b => graphFluct p hL gp n b v) a 0 = 0 := by
  have hg1 := (((contDiffAt_graphFluct_five hL gp n a hv).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
    a ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))
  have hcomp : HasDerivAt (fun b : ℝ => (coordCLM 0) (graphFluct p hL gp n b v))
      ((coordCLM 0) (fderiv ℝ (fun y : ℝ × X => graphFluct p hL gp n y.1 y.2) (a, v) (1, 0))) a :=
    (coordCLM 0).hasFDerivAt.comp_hasDerivAt a hg1
  have heq : (fun b : ℝ => (coordCLM 0) (graphFluct p hL gp n b v)) = fun _ => 0 := funext fun b =>
    avg_graphFluct hL gp n b hv
  rw [heq] at hcomp
  have h1 := hcomp.unique (hasDerivAt_const a 0)
  rw [show deriv (fun b => graphFluct p hL gp n b v) a = _ from hg1.deriv]; exact h1

private lemma deriv_graphU_eq_graphFluct_pos {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) {j : ℕ} (hj : j ≠ 0) :
    deriv (fun b => graphU p hL gp n b v) a j = deriv (fun b => graphFluct p hL gp n b v) a j := by
  have hf1 : HasDerivAt (fun b : ℝ => flat b) (flat 1) a :=
    (flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)).congr_deriv (by simp [flatCLM_apply])
  have hg1 := (((contDiffAt_graphFluct_five hL gp n a hv).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
    a ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))
  have hsum : HasDerivAt (fun b => graphU p hL gp n b v) (flat 1 + deriv (fun b => graphFluct p hL gp n b v) a) a :=
    hf1.add (hg1.congr_deriv hg1.deriv.symm)
  rw [hsum.deriv, lp.coeFn_add, Pi.add_apply, flat_apply, ite_eq_right hj, zero_add]

private lemma graphChart_duhamel_j {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {j : ℕ} (hj : j ≠ 0) {v : X} (hvR : ‖v‖ < gp.R_g) {t₀ : ℝ} (ht₀ : t₀ ≤ 0)
    {u : ℝ → X} {y : ℝ → X} (hu_cont : Continuous u)
    (hu_le_R : ∀ s ∈ Icc t₀ 0, ‖u s‖ ≤ gp.R_g)
    (hy_j : ∀ t ≤ 0, y t j = -((μ p j)⁻¹ * proj n v j) +
      ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j)
    (hcut_int : ∀ t ≤ 0, IntegrableOn
      (fun τ : ℝ => Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) (Ici 0)) :
    ∀ t ∈ Icc t₀ 0,
      Real.exp (μ p j * t) * y t j = Real.exp (μ p j * t₀) * y t₀ j +
        ∫ s in t₀..t, Real.exp (μ p j * s) * F p n 0 (u s) v j := by
  have hμ_pos : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
  intro t ht
  have hsplit : ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j =
      (∫ τ in Ioc (0 : ℝ) (t - t₀), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) +
      ∫ τ in Ioi (t - t₀), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      ← MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := t - t₀)) measurableSet_Ioi
        ((hcut_int t ht.2).mono_set fun x hx => le_of_lt hx.1)
        ((hcut_int t ht.2).mono_set fun x (hx : x ∈ Ioi (t - t₀)) => by
          have hx' : t - t₀ < x := hx; change 0 ≤ x; linarith [ht.1]),
      Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr ht.1)]
  have htail : ∫ τ in Ioi (t - t₀), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j =
      Real.exp (-μ p j * (t - t₀)) *
        ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t₀ - τ), v) j := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    let g₁ : ℝ → ℝ := fun τ => Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j
    have hch : ∫ τ in Ioi (0 : ℝ), g₁ (τ + (t - t₀)) = ∫ τ in Ioi (t - t₀), g₁ τ := by
      have h1 := MeasureTheory.integral_indicator (μ := volume) (s := Ioi (0 : ℝ))
        (measurableSet_Ioi (a := (0 : ℝ))) (f := fun τ => g₁ (τ + (t - t₀)))
      have h2 := MeasureTheory.integral_indicator (μ := volume) (s := Ioi (t - t₀))
        (measurableSet_Ioi (a := t - t₀)) (f := g₁)
      have hind : (Ioi (0 : ℝ)).indicator (fun τ => g₁ (τ + (t - t₀))) =
          fun τ => (Ioi (t - t₀)).indicator g₁ (τ + (t - t₀)) := funext fun τ => by
        by_cases hτ : 0 < τ
        · simp [Set.indicator_of_mem, hτ, show t - t₀ < τ + (t - t₀) by linarith]
        · simp [Set.indicator_of_notMem, hτ, show ¬(t - t₀ < τ + (t - t₀)) by linarith]
      rw [← h1, hind, MeasureTheory.integral_add_right_eq_self ((Ioi (t - t₀)).indicator g₁) (t - t₀), h2]
    change ∫ τ in Ioi (t - t₀), g₁ τ = _
    rw [← hch, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    change Real.exp (-μ p j * (τ + (t - t₀))) * cutoffNonlin p gp.R_g n (u (t - (τ + (t - t₀))), v) j = _
    rw [show t - (τ + (t - t₀)) = t₀ - τ by ring, ← mul_assoc, ← Real.exp_add,
      show -μ p j * (t - t₀) + -μ p j * τ = -μ p j * (τ + (t - t₀)) by ring]
  have hhead : ∫ τ in Ioc (0 : ℝ) (t - t₀), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j =
      Real.exp (-μ p j * t) * ∫ s in t₀..t, Real.exp (μ p j * s) * (F p n 0 (u s) v j + proj n v j) := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.1)]
    have hch := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => Real.exp (-μ p j * (t - s)) * (coordCLM j) (cutoffNonlin p gp.R_g n (u s, v)))
      t (a := 0) (b := t - t₀)
    have hch' : ∫ τ in (0 : ℝ)..(t - t₀), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j =
        ∫ s in t₀..t, Real.exp (-μ p j * (t - s)) * (coordCLM j) (cutoffNonlin p gp.R_g n (u s, v)) := by
      rw [show t - (t - t₀) = t₀ by ring, sub_zero] at hch
      rw [← hch]; refine intervalIntegral.integral_congr fun τ _ => by
        simp only [sub_sub_cancel, coordCLM_apply]
    rw [hch', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [coordCLM_apply, gp.hcut_eq n _ _ (hu_le_R s ⟨hs.1, hs.2.trans ht.2⟩) hvR, lp.coeFn_add, Pi.add_apply,
      ← mul_assoc, ← Real.exp_add, show -μ p j * t + μ p j * s = -μ p j * (t - s) by ring]
  have hF_ii : IntervalIntegrable (fun s : ℝ => Real.exp (μ p j * s) * F p n 0 (u s) v j) volume t₀ t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
    intro s hs
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      ((coordCLM j).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fun z : X × X => F p n 0 z.1 z.2) (f := fun r => (u r, v))
          (continuousAt_F_uv hL n (gp.hsafe _ _ (by linarith [hu_le_R s ⟨hs.1, hs.2.trans ht.2⟩, gp.hR_pos]) hvR))
          (hu_cont.prodMk continuous_const).continuousAt))).continuousWithinAt
  have hP_ii : IntervalIntegrable (fun s : ℝ => Real.exp (μ p j * s) * proj n v j) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
  have hproj_int : ∫ s in t₀..t, Real.exp (μ p j * s) * proj n v j =
      (Real.exp (μ p j * t) - Real.exp (μ p j * t₀)) * ((μ p j)⁻¹ * proj n v j) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun x => Real.exp (μ p j * x) * (μ p j)⁻¹) (Real.exp (μ p j * s)) s :=
      fun s _ => (((hasDerivAt_id s).const_mul (μ p j)).exp.mul_const _).congr_deriv
        (by simp; field_simp [hμ_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]; ring
  rw [hy_j t ht.2, hy_j t₀ ht₀, hsplit, htail, hhead]
  have hfun : (fun s => Real.exp (μ p j * s) * (F p n 0 (u s) v j + proj n v j)) =
      fun s => Real.exp (μ p j * s) * F p n 0 (u s) v j + Real.exp (μ p j * s) * proj n v j :=
    funext fun _ => by ring
  rw [hfun, intervalIntegral.integral_add hF_ii hP_ii, hproj_int]
  have he1 : Real.exp (μ p j * t) * Real.exp (-μ p j * (t - t₀)) = Real.exp (μ p j * t₀) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have he2 : Real.exp (μ p j * t) * Real.exp (-μ p j * t) = 1 := by rw [← Real.exp_add]; simp
  calc _ = Real.exp (μ p j * t) * -((μ p j)⁻¹ * proj n v j) +
        (Real.exp (μ p j * t) * Real.exp (-μ p j * t)) *
          ((∫ s in t₀..t, Real.exp (μ p j * s) * F p n 0 (u s) v j) +
           (Real.exp (μ p j * t) - Real.exp (μ p j * t₀)) * ((μ p j)⁻¹ * proj n v j)) +
        (Real.exp (μ p j * t) * Real.exp (-μ p j * (t - t₀))) *
          ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t₀ - τ), v) j := by ring
    _ = _ := by rw [he1, he2]; ring

private lemma hasDerivAt_graphFluct_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    HasDerivAt (fun b : ℝ => graphFluct p hL gp n b v)
      (deriv (fun b : ℝ => graphFluct p hL gp n b v) a) a := by
  have h1 : HasDerivAt (fun b : ℝ => graphFluct p hL gp n b v)
      (fderiv ℝ (fun z : ℝ × X => graphFluct p hL gp n z.1 z.2) (a, v) (1, 0)) a := by
    let F_g : ℝ × X → X := fun z => graphFluct p hL gp n z.1 z.2
    have hfd : HasFDerivAt F_g (fderiv ℝ F_g (a, v)) (a, v) :=
      ((contDiffAt_graphFluct_five hL gp n a hv).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun b : ℝ => (b, v)) ((1 : ℝ), (0 : X)) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a v)
    have hcomp : HasDerivAt (F_g ∘ fun b : ℝ => (b, v)) (fderiv ℝ F_g (a, v) (1, 0)) a :=
      hfd.comp_hasDerivAt a hc
    exact hcomp
  exact h1.congr_deriv h1.deriv.symm

private lemma continuous_Q : Continuous Q := by
  have heq : (⇑QCLM : X → X) = Q := funext QCLM_eq_Q
  exact heq ▸ QCLM.continuous

private lemma continuous_avg : Continuous avg := avgCLM.continuous

private lemma invariantAt_lap_pos {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} (_ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g)
    {j : ℕ} (hj : j ≠ 0) {t₀ : ℝ} (ht₀_neg : t₀ < 0)
    {α : ℝ → ℝ} {y u : ℝ → X}
    (hα0 : α 0 = a) (hu0 : u 0 = graphU p hL gp n a v)
    (hy_eq : ∀ t ≤ 0, y t = graphFluct p hL gp n (α t) v)
    (hu_cont : Continuous u) (hu_le_R : ∀ s ∈ Icc t₀ 0, ‖u s‖ ≤ gp.R_g)
    (hα_deriv : HasDerivWithinAt α (avg (F p n 0 (graphU p hL gp n a v) v)) (Icc t₀ 0) 0)
    (hy_j : ∀ t ≤ 0, y t j = -((μ p j)⁻¹ * proj n v j) +
      ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) :
    (avg (F p n 0 (graphU p hL gp n a v) v) • deriv (fun b => graphU p hL gp n b v) a -
       F p n 0 (graphU p hL gp n a v) v) j = -μ p j * graphU p hL gp n a v j := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hμ_pos : 0 < μ p j := mu_pos hL (Nat.pos_of_ne_zero hj)
  have hcut_int : ∀ t ≤ 0, IntegrableOn
      (fun τ : ℝ => Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) (Ici 0) := by
    intro t _
    obtain ⟨M0, _, hM0⟩ := (gp.hcut_smooth n).of_zero_bound
    refine (((integrableOn_exp_mul_Ioi (a := -μ p j) (by linarith) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).mul_const M0).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((coordCLM j).continuous.comp (continuous_iff_continuousAt.mpr fun τ =>
          ContinuousAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun r => (u (t - r), v))
            ((gp.hcut_smooth n).contDiffOn_one.continuousOn.continuousAt
              ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
                ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hvR⟩))
            ((hu_cont.comp (continuous_const.sub continuous_id)).prodMk continuous_const).continuousAt))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with τ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        ((lp.norm_apply_le_norm (by simp) _ j).trans
          (hM0 _ ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hvR⟩))
        (Real.exp_pos _).le
  have hduhamel := graphChart_duhamel_j hL gp n hj hvR ht₀_neg.le hu_cont hu_le_R hy_j hcut_int
  have hF_c_Icc : ContinuousOn (fun s : ℝ => Real.exp (μ p j * s) * F p n 0 (u s) v j) (Icc t₀ 0) :=
    fun s hs => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      ((coordCLM j).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fun z : X × X => F p n 0 z.1 z.2) (f := fun r => (u r, v))
          (continuousAt_F_uv hL n (gp.hsafe _ _ (by linarith [hu_le_R s hs, gp.hR_pos]) hvR))
          (hu_cont.prodMk continuous_const).continuousAt))).continuousWithinAt
  have hd_lhs : HasDerivWithinAt (fun t : ℝ => Real.exp (μ p j * t) * y t j)
      (F p n 0 (graphU p hL gp n a v) v j) (Icc t₀ 0) 0 := by
    have hftc := (hasDerivWithinAt_integral_Icc ht₀_neg.le hF_c_Icc ⟨ht₀_neg.le, le_rfl⟩).const_add
      (Real.exp (μ p j * t₀) * y t₀ j)
    simp only [mul_zero, Real.exp_zero, one_mul, hu0] at hftc
    exact hftc.congr (fun t ht => hduhamel t ht) (hduhamel 0 ⟨ht₀_neg.le, le_rfl⟩)
  have hd_y_chain : HasDerivWithinAt (fun t : ℝ => y t j)
      (avg (F p n 0 (graphU p hL gp n a v) v) * deriv (fun b => graphFluct p hL gp n b v) a j)
      (Icc t₀ 0) 0 := by
    have hg1 := hasDerivAt_graphFluct_a hL gp n a hvR
    have hcomp := (coordCLM j).hasFDerivAt.comp_hasDerivAt a hg1
    have hd_g : HasDerivAt (fun b : ℝ => graphFluct p hL gp n b v j)
        (deriv (fun b => graphFluct p hL gp n b v) a j) a := hcomp
    exact ((hα0 ▸ hd_g : HasDerivAt _ _ (α 0)).comp_hasDerivWithinAt 0 hα_deriv).congr_deriv (by rw [hα0]; ring)
      |>.congr (fun t ht => by change y t j = graphFluct p hL gp n (α t) v j; rw [hy_eq t ht.2])
        (by change y 0 j = graphFluct p hL gp n (α 0) v j; rw [hy_eq 0 le_rfl])
  have hd_prod : HasDerivWithinAt (fun t : ℝ => Real.exp (μ p j * t) * y t j)
      (μ p j * y 0 j + avg (F p n 0 (graphU p hL gp n a v) v) * deriv (fun b => graphFluct p hL gp n b v) a j)
      (Icc t₀ 0) 0 := by
    have he : HasDerivWithinAt (fun t : ℝ => Real.exp (μ p j * t)) (μ p j) (Icc t₀ 0) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (μ p j)).exp).congr_deriv
        (by simp only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul])).hasDerivWithinAt
    exact (he.mul hd_y_chain).congr_deriv (by simp only [mul_zero, Real.exp_zero, one_mul])
  have heq_d := (uniqueDiffOn_Icc ht₀_neg 0 ⟨ht₀_neg.le, le_rfl⟩).eq_deriv _ hd_lhs hd_prod
  have hy0_eq : y 0 j = graphU p hL gp n a v j := by
    rw [hy_eq 0 le_rfl, hα0, graphU, lp.coeFn_add, Pi.add_apply, flat_apply, ite_eq_right hj, zero_add]
  rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    deriv_graphU_eq_graphFluct_pos hL gp n a hvR hj, ← hy0_eq]
  linarith

private lemma invariantAt_hy_j {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) {j : ℕ} (hj : j ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    let η := gp.ηmax
    let w := histFix p hL gp n (a, v) η
    let u := fun r => flat (Real.exp (-η * min r 0) * (w (clampNeg r)).1) +
      Real.exp (-η * min r 0) • (w (clampNeg r)).2
    (Real.exp (-η * min t 0) • (w (clampNeg t)).2) j =
      -((μ p j)⁻¹ * proj n v j) +
      ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j := by
  intro η w u
  have hη := hηmax_mem gp
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : η < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let f : Hist X := compHistP η η (histNonlin p gp n) (w, (a, v))
  have ht' := congrArg (fun x : Hist (ℝ × X) => (x ⟨t, mem_Iic.mpr ht⟩).2)
    (histFix_eq hL gp n (q := (a, v)) hvR hη)
  rw [min_eq_left ht, show clampNeg t = ⟨t, mem_Iic.mpr ht⟩ from Subtype.ext (min_eq_left ht), ht',
    FunLike.coe_add, Pi.add_apply, Prod.snd_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lpInit_apply, lpOp_apply_snd]; dsimp only
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_neg, Pi.neg_apply, invLapQ_apply,
    ite_eq_right hj, mul_add, ← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring,
    Real.exp_zero, one_mul]
  refine congrArg (-((μ p j)⁻¹ * proj n v j) + ·) ?_
  have hker_int := lpOp_kernel_integrable hη1 f ⟨t, mem_Iic.mpr ht⟩
  change Real.exp (-η * t) * (coordCLM j) (∫ τ in Ici (0 : ℝ), _) = _
  rw [← ContinuousLinearMap.integral_comp_comm (coordCLM j) hker_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun τ hτ => ?_
  have hτ0 : 0 ≤ τ := mem_Ici.mp hτ
  have hf_s : f (clampNeg (t - τ)) = Real.exp (η * (t - τ)) • cutoffNonlin p gp.R_g n (u (t - τ), v) := by
    have h1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w (q := (a, v)) hvR (clampNeg (t - τ))
    rw [h1, clampNeg_val_of_nonpos (by linarith)]
    simp only [histNonlin, combCLM_apply, u, min_eq_left (by linarith : t - τ ≤ 0)]
    rfl
  rw [coordCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heat_apply p τ hτ0, Q_apply,
    ite_eq_right hj, hf_s, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  calc Real.exp (-η * t) * (Real.exp (η * τ) * (Real.exp (-μ p j * τ) * (Real.exp (η * (t - τ)) *
          cutoffNonlin p gp.R_g n (u (t - τ), v) j)))
      = (Real.exp (-η * t) * Real.exp (η * τ) * Real.exp (η * (t - τ))) *
          (Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j) := by ring
    _ = Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j := by
        rw [← Real.exp_add, ← Real.exp_add, show -η * t + η * τ + η * (t - τ) = 0 by ring,
          Real.exp_zero, one_mul]

private lemma invariantAt_alpha_deriv {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) {t₀ : ℝ} (ht₀_neg : t₀ < 0)
    {α : ℝ → ℝ} {u : ℝ → X}
    (hα_eq : ∀ t ≤ 0, α t = a - t * avg v - ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)))
    (hu_cont : Continuous u) (hu0 : u 0 = graphU p hL gp n a v)
    (hu_le_R : ∀ s ∈ Icc t₀ 0, ‖u s‖ ≤ gp.R_g) :
    HasDerivWithinAt α (avg (F p n 0 (graphU p hL gp n a v) v)) (Icc t₀ 0) 0 := by
  have hg_c : Continuous (fun s : ℝ => avg (cutoffNonlin p gp.R_g n (u s, v))) :=
    continuous_avg.comp (continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun r => (u r, v))
        ((gp.hcut_smooth n).contDiffOn_one.continuousOn.continuousAt
          ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
            ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hvR⟩))
        (hu_cont.prodMk continuous_const).continuousAt)
  have hftc : HasDerivAt (fun t : ℝ => a - t * avg v - ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)))
      (-avg v + avg (cutoffNonlin p gp.R_g n (u 0, v))) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ => a - t * avg v) (-avg v) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) a).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const (avg v))
      simpa using h
    have hd2 : HasDerivAt (fun t : ℝ => ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)))
        (-avg (cutoffNonlin p gp.R_g n (u 0, v))) 0 := by
      have h := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 0)
        (hg_c.stronglyMeasurableAtFilter volume (𝓝 0)) hg_c.continuousAt
      rw [show (fun t : ℝ => ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v))) =
        fun t : ℝ => -(∫ s in (0 : ℝ)..t, avg (cutoffNonlin p gp.R_g n (u s, v))) from
        funext fun t => intervalIntegral.integral_symm 0 t]
      exact h.neg
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hval : -avg v + avg (cutoffNonlin p gp.R_g n (u 0, v)) = avg (F p n 0 (graphU p hL gp n a v) v) := by
    rw [gp.hcut_eq n _ _ (hu_le_R 0 ⟨ht₀_neg.le, le_rfl⟩) hvR, hu0,
      show avg (F p n 0 _ v + proj n v) = avg (F p n 0 _ v) + avg (proj n v) from map_add avgCLM _ _,
      show avg (proj n v) = avg v by simp [avg, proj_apply]]; ring
  rw [hval] at hftc
  exact hftc.hasDerivWithinAt.congr (fun t ht => hα_eq t ht.2) (hα_eq 0 le_rfl)

private lemma invariantAt_alpha_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) {t : ℝ} (ht : t ≤ 0) :
    let η := gp.ηmax
    let w := histFix p hL gp n (a, v) η
    let u := fun r => flat ((Real.exp (-η * min r 0) • w (clampNeg r)).1) +
      (Real.exp (-η * min r 0) • w (clampNeg r)).2
    (Real.exp (-η * min t 0) • w (clampNeg t)).1 =
      a - t * avg v - ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)) := by
  intro η w u
  have hη := hηmax_mem gp
  have hη0 : 0 < η := lt_of_lt_of_le gp.hη₀_pos hη.1
  let f : Hist X := compHistP η η (histNonlin p gp n) (w, (a, v))
  have ht' := congrArg (fun x : Hist (ℝ × X) => (x ⟨t, mem_Iic.mpr ht⟩).1)
    (histFix_eq hL gp n (q := (a, v)) hvR hη)
  have hlhs : (Real.exp (-η * min t 0) • w (clampNeg t)).1 = Real.exp (-η * t) * (w ⟨t, mem_Iic.mpr ht⟩).1 := by
    change Real.exp (-η * min t 0) * (w (clampNeg t)).1 = _
    rw [min_eq_left ht, show clampNeg t = ⟨t, mem_Iic.mpr ht⟩ from Subtype.ext (min_eq_left ht)]
  rw [hlhs, ht', FunLike.coe_add, Pi.add_apply, Prod.fst_add, lpInit_apply, lpOp_apply_fst]
  unfold lpOpFun1; dsimp only
  have hcancel : Real.exp (-η * t) * (Real.exp (η * t) * (a - t * avg v)) = a - t * avg v := by
    rw [← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero, one_mul]
  rw [mul_add, mul_neg, hcancel]
  have hI_eq : Real.exp (-η * t) * ∫ s in t..(0 : ℝ), Real.exp (η * (t - s)) * avg (f (clampNeg s)) =
      ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)) := by
    calc Real.exp (-η * t) * ∫ s in t..(0 : ℝ), Real.exp (η * (t - s)) * avg (f (clampNeg s))
        = ∫ s in t..(0 : ℝ), Real.exp (-η * t) * (Real.exp (η * (t - s)) * avg (f (clampNeg s))) :=
          (intervalIntegral.integral_const_mul (Real.exp (-η * t)) _).symm
      _ = ∫ s in t..(0 : ℝ), avg (cutoffNonlin p gp.R_g n (u s, v)) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le ht] at hs
            have h1 := compHistP_histNonlin_eval gp n (α := η) (β := η) hη0.le w (q := (a, v)) hvR (clampNeg s)
            have hv_eq : (clampNeg s).val = s := clampNeg_val_of_nonpos hs.2
            have hcomb : combCLM (Real.exp (-η * (clampNeg s).val) • w (clampNeg s)) = u s := by
              rw [combCLM_apply]; dsimp only [u]; rw [hv_eq, min_eq_left hs.2]
            have hf_s : f (clampNeg s) = Real.exp (η * s) • cutoffNonlin p gp.R_g n (u s, v) := by
              change compHistP η η (histNonlin p gp n) (w, (a, v)) (clampNeg s) = _
              rw [h1]; simp only [histNonlin]; rw [hcomb, hv_eq]
            rw [hf_s, show avg (Real.exp (η * s) • cutoffNonlin p gp.R_g n (u s, v)) =
                Real.exp (η * s) * avg (cutoffNonlin p gp.R_g n (u s, v)) from map_smul avgCLM _ _,
              show Real.exp (-η * t) * (Real.exp (η * (t - s)) * (Real.exp (η * s) * avg (cutoffNonlin p gp.R_g n (u s, v)))) =
                (Real.exp (-η * t) * Real.exp (η * (t - s)) * Real.exp (η * s)) * avg (cutoffNonlin p gp.R_g n (u s, v)) by ring,
              ← Real.exp_add, ← Real.exp_add, show -η * t + η * (t - s) + η * s = 0 by ring, Real.exp_zero, one_mul]
  rw [hI_eq]; ring

private lemma invariantAt_alpha0 {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) :
    (Real.exp (-gp.ηmax * min 0 0) • histFix p hL gp n (a, v) gp.ηmax (clampNeg 0)).1 = a := by
  have hη := hηmax_mem gp
  have hη0 : 0 < gp.ηmax := lt_of_lt_of_le gp.hη₀_pos hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  set η := gp.ηmax
  let w := histFix p hL gp n (a, v) η
  have h0 := congrArg (fun x : Hist (ℝ × X) => (x zeroIic).1) (histFix_eq hL gp n (q := (a, v)) hvR hη)
  have hinit0 : (lpInit p hL η hη0 n (a, v) zeroIic).1 = a := by simp [lpInit_apply, zeroIic]
  have hop0 : (lpOp p hL η hη0 hη1 (compHistP η η (histNonlin p gp n) (w, (a, v))) zeroIic).1 = 0 := by
    simp [lpOp_apply_fst, lpOpFun1, zeroIic]
  change Real.exp (-η * min 0 0) * (w (clampNeg 0)).1 = a
  have hc0 : clampNeg 0 = zeroIic := Subtype.ext (min_self 0)
  have he0 : Real.exp (-η * min 0 0) = 1 := by rw [min_self, mul_zero, Real.exp_zero]
  rw [he0, one_mul, hc0, h0, FunLike.coe_add, Pi.add_apply, Prod.fst_add, hinit0, hop0, add_zero]

private lemma invariantAt_hy_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hvR : ‖v‖ < gp.R_g) {t : ℝ} (ht : t ≤ 0) :
    (Real.exp (-gp.ηmax * min t 0) • histFix p hL gp n (a, v) gp.ηmax (clampNeg t)).2 =
      graphFluct p hL gp n
        (Real.exp (-gp.ηmax * min t 0) • histFix p hL gp n (a, v) gp.ηmax (clampNeg t)).1 v := by
  set η := gp.ηmax
  let w := histFix p hL gp n (a, v) η
  have hs' := congrArg Prod.snd (histFix_shift hL gp n a hvR ht ⟨0, mem_Iic.mpr le_rfl⟩)
  have hsimp : Real.exp (-η * t) • (w ⟨t, mem_Iic.mpr ht⟩).2 =
      (histFix p hL gp n ((Real.exp (-η * t) • w ⟨t, mem_Iic.mpr ht⟩).1, v) η zeroIic).2 := by
    have hsub : (⟨t + 0, mem_Iic.mpr (by linarith)⟩ : Iic (0 : ℝ)) = ⟨t, mem_Iic.mpr ht⟩ :=
      Subtype.ext (add_zero t)
    have h1 : (Real.exp (η * 0) • Real.exp (-η * (t + 0)) • (w ⟨t + 0, mem_Iic.mpr (by linarith)⟩).2) =
        Real.exp (-η * t) • (w ⟨t, mem_Iic.mpr ht⟩).2 := by
      rw [mul_zero, Real.exp_zero, one_smul, hsub, add_zero]
    rw [← h1]; exact hs'
  have hc : clampNeg t = ⟨t, mem_Iic.mpr ht⟩ := Subtype.ext (min_eq_left ht)
  change (Real.exp (-η * min t 0) • w (clampNeg t)).2 = _
  rw [min_eq_left ht, hc, Prod.smul_snd]
  exact hsimp

theorem invariantAt_graphChart {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    let g : Chart := ⟨gp.A_g, gp.V_g, gp.V_g, graphFluct p hL gp n, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
    invariantAt p n g a v := by
  intro g
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  set η := gp.ηmax
  let w := histFix p hL gp n (a, v) η
  let α : ℝ → ℝ := fun t => (Real.exp (-η * min t 0) • w (clampNeg t)).1
  let y : ℝ → X := fun t => (Real.exp (-η * min t 0) • w (clampNeg t)).2
  let u : ℝ → X := fun t => flat (α t) + y t
  have hα0 : α 0 = a := invariantAt_alpha0 hL gp n a hvR
  have hy_eq : ∀ t ≤ 0, y t = graphFluct p hL gp n (α t) v :=
    fun t ht => invariantAt_hy_eq hL gp n a hvR ht
  have hu0 : u 0 = graphU p hL gp n a v := by
    change flat (α 0) + y 0 = flat a + graphFluct p hL gp n a v; rw [hy_eq 0 le_rfl, hα0]
  have hu_cont : Continuous u := by
    have hew : Continuous (fun t : ℝ => Real.exp (-η * min t 0) • w (clampNeg t)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))).smul
        (w.continuous.comp continuous_clampNeg)
    have hα_c : Continuous α := continuous_fst.comp hew
    have hy_c : Continuous y := continuous_snd.comp hew
    exact (flatCLM.continuous.comp hα_c).add hy_c
  have hR_lt : ‖u 0‖ < gp.R_g := by rw [hu0]; linarith [norm_graphU_lt hL gp n ha hv, gp.hR_pos]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt (continuous_norm.comp hu_cont) continuous_const) (0 : ℝ) hR_lt
  set t₀ := -δ / 2 with ht₀_def
  have ht₀_neg : t₀ < 0 := by rw [ht₀_def]; linarith
  have hu_le_R : ∀ s ∈ Icc t₀ 0, ‖u s‖ ≤ gp.R_g := fun s hs =>
    (hδ_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2]; linarith [hs.1, ht₀_def])).le
  have hα_deriv : HasDerivWithinAt α (avg (F p n 0 (graphU p hL gp n a v) v)) (Icc t₀ 0) 0 :=
    invariantAt_alpha_deriv hL gp n a hvR ht₀_neg
      (fun t ht => invariantAt_alpha_eq hL gp n a hvR ht) hu_cont hu0 hu_le_R
  have hlap : lap p (graphU p hL gp n a v)
      (avg (F p n 0 (graphU p hL gp n a v) v) • deriv (fun b => graphU p hL gp n b v) a -
       F p n 0 (graphU p hL gp n a v) v) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [mu_zero, neg_zero, zero_mul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        deriv_graphU_coord_zero hL gp n a hvR, mul_one]
      change avg (F p n 0 _ v) - avg (F p n 0 _ v) = 0; ring
    · have hy_j : ∀ t ≤ 0, y t j = -((μ p j)⁻¹ * proj n v j) +
          ∫ τ in Ici (0 : ℝ), Real.exp (-μ p j * τ) * cutoffNonlin p gp.R_g n (u (t - τ), v) j :=
        fun t ht => invariantAt_hy_j hL gp n a hvR hj ht
      exact invariantAt_lap_pos hL gp n ha hv hj ht₀_neg hα0 hu0 hy_eq hu_cont hu_le_R hα_deriv hy_j
  exact ⟨avg_graphU hL gp n a hvR, proj_graphU hL gp n a hvR,
    fun hQ => by
      change flat a + graphFluct p hL gp n a v = flat a
      have := norm_graphFluct_le_Q hL gp n a hvR
      rw [hQ, norm_zero, mul_zero] at this
      rw [norm_le_zero_iff.mp this, add_zero],
    safe_graphU hL gp n ha hv, contDiffAt_graphU_five hL gp n a hvR, hlap⟩

theorem invariantAt_of_fluct_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (g : Chart) (hg : g.fluct = graphFluct p hL gp n)
    {a : ℝ} (ha : |a| < gp.A_g) {v : X} (hv : ‖v‖ < gp.V_g) :
    invariantAt p n g a v := by
  have h := invariantAt_graphChart hL gp n ha hv
  have hU : ∀ b w, g.U b w = graphU p hL gp n b w := fun b w => by simp [Chart.U, graphU, hg]
  have hU0 : (⟨gp.A_g, gp.V_g, gp.V_g, graphFluct p hL gp n, fun _ _ => 0, fun _ => 0, fun _ => 0⟩ : Chart).U =
      graphU p hL gp n := rfl
  change avg (g.U a v) = a ∧ proj n (g.U a v) = g.U a v ∧ (Q v = 0 → g.U a v = flat a) ∧
    safe p 0 (g.U a v) v ∧ ContDiffAt ℝ 5 (fun y : ℝ × X => g.U y.1 y.2) (a, v) ∧
    lap p (g.U a v) (avg (F p n 0 (g.U a v) v) • deriv (fun b => g.U b v) a - F p n 0 (g.U a v) v)
  simp_rw [hU]
  simpa only [invariantAt, hU0] using h

/-! ### 4. Transverse exponential contraction for frozen `v` -/

private lemma continuousAt_deriv_graphFluct_a {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (a : ℝ) {v : X} (hv : ‖v‖ < gp.R_g) :
    ContinuousAt (fun b => deriv (fun b' => graphFluct p hL gp n b' v) b) a := by
  have hfd := ((contDiffAt_graphFluct_five hL gp n a hv).fderiv_right (m := 0) (by simp)).continuousAt
  have heq : (fun b => deriv (fun b' => graphFluct p hL gp n b' v) b) =ᶠ[𝓝 a]
      fun b => fderiv ℝ (fun z : ℝ × X => graphFluct p hL gp n z.1 z.2) (b, v) (1, 0) := by
    have hev_cd : ∀ᶠ y : ℝ × X in 𝓝 (a, v),
        ContDiffAt ℝ 5 (fun z : ℝ × X => graphFluct p hL gp n z.1 z.2) y :=
      (contDiffAt_graphFluct_five hL gp n a hv).eventually (by simp)
    have hmem : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ 5 (fun z : ℝ × X => graphFluct p hL gp n z.1 z.2) (b, v) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hev_cd
    filter_upwards [hmem] with b hb
    exact (((hb.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
      b ((hasDerivAt_id b).prodMk (hasDerivAt_const b v))).deriv
  exact (ContinuousAt.comp (g := fun z : ℝ × X => (fderiv ℝ (fun y : ℝ × X => graphFluct p hL gp n y.1 y.2) z) (1, 0))
    (f := fun b : ℝ => (b, v)) (hfd.clm_apply continuousAt_const)
    (continuousAt_id.prodMk continuousAt_const)).congr heq.symm

private def transQ {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (v : X) (u : ℝ → X) (t : ℝ) : X :=
  Q (u t) - graphFluct p hL gp n (avg (u t)) v

private def transG {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (v : X) (u : ℝ → X) (t : ℝ) : X :=
  let a := avg (u t)
  let df := F p n 0 (u t) v - F p n 0 (graphU p hL gp n a v) v
  Q df - avg df • deriv (fun b => graphFluct p hL gp n b v) a

private lemma transverse_mild_coord_pos {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {u₀ v : X} (hv : ‖v‖ < gp.V_g) {u : ℝ → X}
    (hm : mild p n 1 0 (Icc 0 T) (proj n u₀) (fun r => F p n 0 (u r) v) u)
    (ha_bd : ∀ r ∈ Icc 0 T, |avg (u r)| < gp.A_g)
    (hf_c : ContinuousOn (fun r => F p n 0 (u r) v) (Icc 0 T))
    (hfg_c : ContinuousOn (fun r => F p n 0 (graphU p hL gp n (avg (u r)) v) v) (Icc 0 T))
    (hB_c : ContinuousOn (fun r => deriv (fun b => graphFluct p hL gp n b v) (avg (u r))) (Icc 0 T))
    (ha_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun s => avg (u s)) (avg (F p n 0 (u r) v)) (Icc 0 T) r)
    (hint_g : IntervalIntegrable (fun r => heat p (t - r) (transG hL gp n v u r)) volume 0 t)
    {j : ℕ} (hj : j ≠ 0) :
    transQ hL gp n v u t j =
      (heat p t (transQ hL gp n v u 0) + ∫ r in (0 : ℝ)..t, heat p (t - r) (transG hL gp n v u r)) j := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  let a := fun r => avg (u r)
  let B := fun r => deriv (fun b => graphFluct p hL gp n b v) (a r)
  let f := fun r => F p n 0 (u r) v
  let fg := fun r => F p n 0 (graphU p hL gp n (a r) v) v
  have hu_j : u t j = Real.exp (-μ p j * t) * u 0 j +
      ∫ r in (0 : ℝ)..t, Real.exp (-μ p j * (t - r)) * f r j := by
    obtain ⟨_, hint_r, heq_r⟩ := hm.2.2 t ht; dsimp only at hint_r heq_r
    have hu0_eq : u 0 = proj n u₀ := by
      have h := (hm.2.2 0 ⟨le_rfl, hT⟩).2.2; dsimp only at h; simpa [sub_zero, mul_zero, heat_zero] using h
    rw [← hu0_eq] at heq_r
    have h := congrArg (coordCLM j) heq_r
    rw [map_add, ← (coordCLM j).intervalIntegral_comp_comm hint_r] at h
    change u t j = (heat p (1 * (t - 0)) (u 0)) j + _ at h
    simp only [sub_zero, one_mul] at h; rw [heat_apply p t ht.1] at h; rw [h]
    refine congrArg (Real.exp (-μ p j * t) * u 0 j + ·) ?_
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [coordCLM_apply, heat_apply p (t - s) (sub_nonneg.mpr hs.2)]
  have hinv_lap : ∀ r ∈ Icc 0 T,
      μ p j * graphFluct p hL gp n (a r) v j = fg r j - avg (fg r) * B r j := fun r hr => by
    have hinv := (invariantAt_graphChart hL gp n (ha_bd r hr) hv).2.2.2.2.2 j
    have hUeq : (⟨gp.A_g, gp.V_g, gp.V_g, graphFluct p hL gp n, fun _ _ => 0, fun _ => 0, fun _ => 0⟩ : Chart).U =
        graphU p hL gp n := rfl
    rw [hUeq, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      deriv_graphU_eq_graphFluct_pos hL gp n (a r) hvR hj] at hinv
    have hyj : graphU p hL gp n (a r) v j = graphFluct p hL gp n (a r) v j := by
      rw [graphU, lp.coeFn_add, Pi.add_apply, flat_apply, ite_eq_right hj, zero_add]
    rw [hyj] at hinv; linarith
  have hy_d : ∀ r ∈ Icc 0 t,
      HasDerivWithinAt (fun s => Real.exp (μ p j * s) * graphFluct p hL gp n (a s) v j)
        (Real.exp (μ p j * r) * (fg r j + avg (f r - fg r) * B r j)) (Icc 0 t) r := fun r hr => by
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hg2 := hasDerivAt_graphFluct_a hL gp n (a r) hvR
    have hd_y := ((coordCLM j).hasFDerivAt.comp_hasDerivAt (a r) hg2)
      |>.comp_hasDerivWithinAt r ((ha_deriv r hrT).mono (Icc_subset_Icc_right ht.2))
    have he : HasDerivWithinAt (fun s : ℝ => Real.exp (μ p j * s)) (μ p j * Real.exp (μ p j * r)) (Icc 0 t) r :=
      ((((hasDerivAt_id r).const_mul (μ p j)).exp).congr_deriv
        (by simp only [id_eq, mul_one]; ring)).hasDerivWithinAt
    refine (he.mul hd_y).congr_deriv ?_
    have havg_sub : avg (f r - fg r) = avg (f r) - avg (fg r) := map_sub avgCLM _ _
    simp only [Function.comp_apply, coordCLM_apply]
    change μ p j * Real.exp (μ p j * r) * graphFluct p hL gp n (a r) v j +
        Real.exp (μ p j * r) * (B r j * avg (f r)) = _
    rw [havg_sub]
    linear_combination Real.exp (μ p j * r) * hinv_lap r hrT
  have hci_fg : ContinuousOn (fun r => Real.exp (μ p j * r) * (fg r j + avg (f r - fg r) * B r j)) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((coordCLM j).continuous.comp_continuousOn (hfg_c.mono (Icc_subset_Icc_right ht.2))).add
        ((avgCLM.continuous.comp_continuousOn ((hf_c.sub hfg_c).mono (Icc_subset_Icc_right ht.2))).mul
          ((coordCLM j).continuous.comp_continuousOn (hB_c.mono (Icc_subset_Icc_right ht.2)))))
  have hy_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun r hr => (hy_d r hr).continuousWithinAt)
    (fun r hr => (hy_d r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (hci_fg.intervalIntegrable_of_Icc ht.1)
  simp only [mul_zero, Real.exp_zero, one_mul] at hy_int
  have hy_t : graphFluct p hL gp n (a t) v j = Real.exp (-μ p j * t) * graphFluct p hL gp n (a 0) v j +
      ∫ r in (0 : ℝ)..t, Real.exp (-μ p j * (t - r)) * (fg r j + avg (f r - fg r) * B r j) := by
    have hmul := congrArg (fun x => Real.exp (-μ p j * t) * x) hy_int
    have hsub : Real.exp (-μ p j * t) *
          ∫ r in (0 : ℝ)..t, Real.exp (μ p j * r) * (fg r j + avg (f r - fg r) * B r j) =
        ∫ r in (0 : ℝ)..t, Real.exp (-μ p j * (t - r)) * (fg r j + avg (f r - fg r) * B r j) := by
      calc _ = ∫ r in (0 : ℝ)..t, Real.exp (-μ p j * t) * (Real.exp (μ p j * r) * (fg r j + avg (f r - fg r) * B r j)) :=
            (intervalIntegral.integral_const_mul (Real.exp (-μ p j * t)) _).symm
        _ = _ := intervalIntegral.integral_congr fun r _ => by
            rw [← mul_assoc, ← Real.exp_add, show -μ p j * t + μ p j * r = -μ p j * (t - r) by ring]
    rw [hsub, mul_sub, ← mul_assoc, ← Real.exp_add,
      show -μ p j * t + μ p j * t = 0 by ring, Real.exp_zero, one_mul] at hmul
    linarith
  have hfu_ii : IntervalIntegrable (fun r => Real.exp (-μ p j * (t - r)) * f r j) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      ((coordCLM j).continuous.comp_continuousOn (hf_c.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
  have hfg_ii : IntervalIntegrable (fun r => Real.exp (-μ p j * (t - r)) * (fg r j + avg (f r - fg r) * B r j)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      (((coordCLM j).continuous.comp_continuousOn (hfg_c.mono (Icc_subset_Icc_right ht.2))).add
        ((avgCLM.continuous.comp_continuousOn ((hf_c.sub hfg_c).mono (Icc_subset_Icc_right ht.2))).mul
          ((coordCLM j).continuous.comp_continuousOn (hB_c.mono (Icc_subset_Icc_right ht.2)))))).intervalIntegrable_of_Icc ht.1
  have hq_t_eq : transQ hL gp n v u t j = u t j - graphFluct p hL gp n (a t) v j := by
    simp only [transQ, lp.coeFn_sub, Pi.sub_apply, Q_apply, ite_eq_right hj, a]
  rw [hq_t_eq, lp.coeFn_add, Pi.add_apply]
  change u t j - graphFluct p hL gp n (a t) v j =
    (heat p t (transQ hL gp n v u 0)) j + (coordCLM j) (∫ r in (0 : ℝ)..t, heat p (t - r) (transG hL gp n v u r))
  rw [← (coordCLM j).intervalIntegral_comp_comm hint_g, heat_apply p t ht.1]
  change u t j - graphFluct p hL gp n (a t) v j =
    Real.exp (-μ p j * t) * (Q (u 0) j - graphFluct p hL gp n (a 0) v j) + _
  rw [Q_apply, ite_eq_right hj, hu_j, hy_t]
  have hmatch : ∫ r in (0 : ℝ)..t, (coordCLM j) (heat p (t - r) (transG hL gp n v u r)) =
      ∫ r in (0 : ℝ)..t, (Real.exp (-μ p j * (t - r)) * f r j -
        Real.exp (-μ p j * (t - r)) * (fg r j + avg (f r - fg r) * B r j)) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
      rw [uIoc_of_le ht.1] at hr
      change (heat p (t - r) (transG hL gp n v u r)) j = _
      rw [heat_apply p (t - r) (sub_nonneg.mpr hr.2)]
      simp only [transG, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Q_apply, ite_eq_right hj]; ring)
  rw [hmatch, intervalIntegral.integral_sub hfu_ii hfg_ii]; ring

private lemma transverse_mild_eq {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {u₀ v : X} (hv : ‖v‖ < gp.V_g) {u : ℝ → X}
    (hm : mild p n 1 0 (Icc 0 T) (proj n u₀) (fun t => F p n 0 (u t) v) u)
    (hu_bd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gp.R_g)
    (ha_bd : ∀ t ∈ Icc 0 T, |avg (u t)| < gp.A_g) :
    ContinuousOn (transQ hL gp n v u) (Icc 0 T) ∧
    ContinuousOn (transG hL gp n v u) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Q (transG hL gp n v u t) = transG hL gp n v u t) ∧
    Q (transQ hL gp n v u 0) = transQ hL gp n v u 0 ∧
    ∀ t ∈ Icc 0 T, transQ hL gp n v u t =
      heat p t (transQ hL gp n v u 0) + ∫ r in (0 : ℝ)..t, heat p (t - r) (transG hL gp n v u r) := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  let a := fun t => avg (u t)
  let y := transQ hL gp n v u
  let B := fun t => deriv (fun b => graphFluct p hL gp n b v) (a t)
  let f := fun t => F p n 0 (u t) v
  let fg := fun t => F p n 0 (graphU p hL gp n (a t) v) v
  let g := transG hL gp n v u
  have hu_c : ContinuousOn u (Icc 0 T) := hm.2.1
  have ha_c : ContinuousOn a (Icc 0 T) := continuous_avg.comp_continuousOn hu_c
  have hy_c : ContinuousOn (fun t => graphFluct p hL gp n (a t) v) (Icc 0 T) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := fun z : ℝ × X => graphFluct p hL gp n z.1 z.2)
      (f := fun r => (a r, v)) (contDiffAt_graphFluct_five hL gp n (a t) hvR).continuousAt
      ((ha_c t ht).prodMk continuousWithinAt_const)
  have hq_c : ContinuousOn y (Icc 0 T) := (continuous_Q.comp_continuousOn hu_c).sub hy_c
  have hf_c : ContinuousOn f (Icc 0 T) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := fun z : X × X => F p n 0 z.1 z.2) (f := fun r => (u r, v))
      (continuousAt_F_uv hL n (gp.hsafe _ _ (by linarith [hu_bd t ht, gp.hR_pos]) hvR))
      ((hu_c t ht).prodMk continuousWithinAt_const)
  have hfg_c : ContinuousOn fg (Icc 0 T) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := fun z : X × X => F p n 0 z.1 z.2)
      (f := fun r => (graphU p hL gp n (a r) v, v))
      (continuousAt_F_uv hL n (safe_graphU hL gp n (ha_bd t ht) hv))
      ((ContinuousAt.comp_continuousWithinAt (g := fun z : ℝ × X => graphU p hL gp n z.1 z.2)
        (f := fun r => (a r, v)) (contDiffAt_graphU_five hL gp n (a t) hvR).continuousAt
        ((ha_c t ht).prodMk continuousWithinAt_const)).prodMk continuousWithinAt_const)
  have hB_c : ContinuousOn B (Icc 0 T) := fun t ht =>
    (continuousAt_deriv_graphFluct_a hL gp n (a t) hvR).comp_continuousWithinAt (ha_c t ht)
  have hg_c : ContinuousOn g (Icc 0 T) :=
    (continuous_Q.comp_continuousOn (hf_c.sub hfg_c)).sub
      ((continuous_avg.comp_continuousOn (hf_c.sub hfg_c)).smul hB_c)
  have hQ_g : ∀ r ∈ Icc 0 T, Q (g r) = g r := fun r _ => by
    ext j; by_cases hj : j = 0
    · subst hj; simp only [Q_apply, ↓reduceIte, g, transG, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [show deriv (fun b => graphFluct p hL gp n b v) (avg (u r)) 0 = 0 from
        deriv_graphFluct_coord_zero hL gp n (a r) hvR]; ring
    · simp [Q_apply, hj]
  have hQ_q0 : Q (y 0) = y 0 := by
    ext j; by_cases hj : j = 0
    · subst hj; simp only [Q_apply, ↓reduceIte, y, transQ, lp.coeFn_sub, Pi.sub_apply]
      rw [show graphFluct p hL gp n (a 0) v 0 = 0 from avg_graphFluct hL gp n (a 0) hvR, sub_self]
    · simp [Q_apply, hj]
  have ha_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (avg (f t)) (Icc 0 T) t := fun t ht =>
    ((hasDerivWithinAt_integral_Icc hT (avgCLM.continuous.comp_continuousOn hf_c) ht).const_add (avg (proj n u₀))).congr
      (fun r hr => avg_mild zero_le_one hr.1 hr hm) (avg_mild zero_le_one ht.1 ht hm)
  refine ⟨hq_c, hg_c, hQ_g, hQ_q0, fun t ht => ?_⟩
  have hint_g : IntervalIntegrable (fun r => heat p (t - r) (g r)) volume 0 t :=
    (continuousOn_heat_apply_pair p (continuousOn_const.sub continuousOn_id)
      (fun _ (hr : _ ∈ Icc 0 t) => sub_nonneg.mpr hr.2) (hg_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  ext j
  by_cases hj : j = 0
  · subst hj
    have hy0 : y t 0 = 0 := by
      simp only [y, transQ, lp.coeFn_sub, Pi.sub_apply, Q_apply, ↓reduceIte]
      rw [show graphFluct p hL gp n (a t) v 0 = 0 from avg_graphFluct hL gp n (a t) hvR, sub_self]
    rw [hy0, lp.coeFn_add, Pi.add_apply, heat_apply p t ht.1]
    have hq00 : transQ hL gp n v u 0 0 = 0 := by
      have := congrArg (fun x : X => x 0) hQ_q0
      simpa [Q_apply, y] using this.symm
    rw [hq00, mul_zero, zero_add]
    change 0 = (coordCLM 0) (∫ r in (0 : ℝ)..t, heat p (t - r) (g r))
    rw [← (coordCLM 0).intervalIntegral_comp_comm hint_g]
    have hzero : ∫ r in (0 : ℝ)..t, (coordCLM 0) (heat p (t - r) (g r)) = 0 := by
      have hc : ∫ r in (0 : ℝ)..t, (coordCLM 0) (heat p (t - r) (g r)) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
          rw [uIoc_of_le ht.1] at hr
          change (heat p (t - r) (g r)) 0 = 0
          rw [heat_apply p (t - r) (sub_nonneg.mpr hr.2), ← hQ_g r ⟨hr.1.le, hr.2.trans ht.2⟩,
            Q_apply, ite_eq_left rfl, mul_zero])
      rw [hc, intervalIntegral.integral_zero]
    exact hzero.symm
  · exact transverse_mild_coord_pos hL gp n hT ht hv hm ha_bd hf_c hfg_c hB_c ha_deriv hint_g hj

theorem norm_transverse_mild_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {u₀ v : X} (hv : ‖v‖ < gp.V_g) {u : ℝ → X}
    (hm : mild p n 1 0 (Icc 0 T) (proj n u₀) (fun t => F p n 0 (u t) v) u)
    (hu_bd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gp.R_g)
    (ha_bd : ∀ t ∈ Icc 0 T, |avg (u t)| < gp.A_g) :
    ∀ t ∈ Icc 0 T,
      ‖Q (u t) - graphFluct p hL gp n (avg (u t)) v‖ ≤
        Real.exp (-(μ p 1 / 2) * t) * ‖Q (u 0) - graphFluct p hL gp n (avg (u 0)) v‖ := by
  have hvR : ‖v‖ < gp.R_g := lt_of_lt_of_le hv gp.hV_le_R
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  obtain ⟨hq_c, hg_c, hQ_g, hQ_q0, hq_mild⟩ := transverse_mild_eq hL gp n hT hv hm hu_bd ha_bd
  let q := transQ hL gp n v u
  let g := transG hL gp n v u
  have hg_bd : ∀ r ∈ Icc 0 T, ‖g r‖ ≤ (μ p 1 / 4) * ‖q r‖ := fun r hr => by
    have hu_r : u r - graphU p hL gp n (avg (u r)) v = q r := by
      ext j; simp only [q, transQ, graphU, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
        flat_apply, Q_apply]
      by_cases hj : j = 0 <;> simp [hj, avg]
    have hf_sub : F p n 0 (u r) v - F p n 0 (graphU p hL gp n (avg (u r)) v) v =
        cutoffNonlin p gp.R_g n (u r, v) - cutoffNonlin p gp.R_g n (graphU p hL gp n (avg (u r)) v, v) := by
      have h1 := gp.hcut_eq n (u r) v (hu_bd r hr) hvR
      have h2 := gp.hcut_eq n (graphU p hL gp n (avg (u r)) v) v
        (by linarith [norm_graphU_lt hL gp n (ha_bd r hr) hv, gp.hR_pos]) hvR
      rw [h1, h2]; abel
    have hdiff_u : ∀ w : X, DifferentiableAt ℝ (fun u' => cutoffNonlin p gp.R_g n (u', v)) w := fun w =>
      DifferentiableAt.comp (g := cutoffNonlin p gp.R_g n) (f := fun u' => (u', v)) w
        (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (w, v)
          ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hvR⟩).differentiableAt
          ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
            ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hvR⟩))
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const v w)).differentiableAt
    have hf_bd : ‖F p n 0 (u r) v - F p n 0 (graphU p hL gp n (avg (u r)) v) v‖ ≤ (gp.C₁ * gp.R_g) * ‖q r‖ := by
      rw [hf_sub, ← hu_r]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hdiff_u w)
        (fun w _ => gp.hcut_Du n w v hvR) (mem_univ _) (mem_univ _)
    set df := F p n 0 (u r) v - F p n 0 (graphU p hL gp n (avg (u r)) v) v
    calc ‖g r‖ ≤ ‖Q df‖ + ‖avg df • deriv (fun b => graphFluct p hL gp n b v) (avg (u r))‖ := norm_sub_le _ _
      _ ≤ ‖df‖ + |avg df| * ‖deriv (fun b => graphFluct p hL gp n b v) (avg (u r))‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add (norm_Q_le _) le_rfl
      _ ≤ ‖df‖ + ‖df‖ * (1 / 4) := add_le_add le_rfl
          (mul_le_mul (lp.norm_apply_le_norm (by simp) _ 0)
            (norm_deriv_graphFluct_a_le hL gp n (avg (u r)) hvR) (norm_nonneg _) (norm_nonneg _))
      _ ≤ 2 * ‖df‖ := by linarith [norm_nonneg df]
      _ ≤ (2 * gp.C₁ * gp.R_g) * ‖q r‖ := by linarith
      _ ≤ (μ p 1 / 4) * ‖q r‖ := mul_le_mul_of_nonneg_right gp.hDu_small (norm_nonneg _)
  let φ : ℝ → ℝ := fun t => Real.exp (μ p 1 * t) * ‖q t‖
  have hQ_g' : ∀ r ∈ Icc 0 T, Q (g r) = g r := hQ_g
  have hQ_q0' : Q (q 0) = q 0 := hQ_q0
  have hφ_c : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hq_c.norm
  have hφ_le : ∀ t ∈ Icc 0 T, φ t ≤ ‖q 0‖ + (μ p 1 / 4) * ∫ r in (0 : ℝ)..t, φ r := fun t ht => by
    have hqt_bd : ‖q t‖ ≤ Real.exp (-μ p 1 * t) * ‖q 0‖ +
        ∫ r in (0 : ℝ)..t, Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖) := by
      have hqm : q t = heat p t (q 0) + ∫ r in (0 : ℝ)..t, heat p (t - r) (g r) := hq_mild t ht
      rw [hqm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← hQ_q0']; exact norm_heat_Q_le p ht.1 (q 0)
      · refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        have hI1 : IntervalIntegrable (fun r => ‖heat p (t - r) (g r)‖) volume 0 t :=
          (continuousOn_heat_apply_pair p (continuousOn_const.sub continuousOn_id)
            (fun _ (hs : _ ∈ Icc 0 t) => sub_nonneg.mpr hs.2)
            (hg_c.mono (Icc_subset_Icc_right ht.2))).norm.intervalIntegrable_of_Icc ht.1
        have hI2 : IntervalIntegrable (fun r => Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖)) volume 0 t :=
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
            (continuousOn_const.mul (hq_c.mono (Icc_subset_Icc_right ht.2)).norm)).intervalIntegrable_of_Icc ht.1
        refine intervalIntegral.integral_mono_on ht.1 hI1 hI2 fun r hr => ?_
        have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
        have hbd1 : ‖heat p (t - r) (Q (g r))‖ ≤ Real.exp (-μ p 1 * (t - r)) * ‖Q (g r)‖ :=
          norm_heat_Q_le p (sub_nonneg.mpr hr.2) (g r)
        rw [hQ_g' r hrT] at hbd1
        exact hbd1.trans (mul_le_mul_of_nonneg_left (hg_bd r hrT) (Real.exp_pos _).le)
    calc φ t ≤ Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * t) * ‖q 0‖ +
            ∫ r in (0 : ℝ)..t, Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖)) :=
          mul_le_mul_of_nonneg_left hqt_bd (Real.exp_pos _).le
      _ = ‖q 0‖ + (μ p 1 / 4) * ∫ r in (0 : ℝ)..t, φ r := by
          rw [mul_add, ← mul_assoc, ← Real.exp_add, show μ p 1 * t + -μ p 1 * t = 0 by ring,
            Real.exp_zero, one_mul]
          refine congrArg (‖q 0‖ + ·) ?_
          calc Real.exp (μ p 1 * t) * ∫ r in (0 : ℝ)..t, Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖)
              = ∫ r in (0 : ℝ)..t, Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖)) :=
                (intervalIntegral.integral_const_mul (Real.exp (μ p 1 * t)) _).symm
            _ = ∫ r in (0 : ℝ)..t, (μ p 1 / 4) * φ r :=
                intervalIntegral.integral_congr fun r _ => by
                  dsimp only [φ]
                  calc Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * (t - r)) * ((μ p 1 / 4) * ‖q r‖))
                      = (Real.exp (μ p 1 * t) * Real.exp (-μ p 1 * (t - r))) * ((μ p 1 / 4) * ‖q r‖) := by ring
                    _ = (μ p 1 / 4) * (Real.exp (μ p 1 * r) * ‖q r‖) := by
                        rw [← Real.exp_add, show μ p 1 * t + -μ p 1 * (t - r) = μ p 1 * r by ring]; ring
            _ = (μ p 1 / 4) * ∫ r in (0 : ℝ)..t, φ r :=
                intervalIntegral.integral_const_mul (μ p 1 / 4) _
  intro t ht
  have hg := gronwall_exp_le hT (by positivity : 0 ≤ μ p 1 / 4) (norm_nonneg (q 0)) hφ_c hφ_le t ht
  have h1 : ‖q t‖ ≤ Real.exp (-(3 * μ p 1 / 4) * t) * ‖q 0‖ := by
    have := mul_le_mul_of_nonneg_left hg (Real.exp_pos (-μ p 1 * t)).le
    dsimp only [φ] at this
    rw [← mul_assoc, ← Real.exp_add, show -μ p 1 * t + μ p 1 * t = 0 by ring, Real.exp_zero, one_mul] at this
    exact this.trans_eq (by
      rw [mul_left_comm, ← Real.exp_add, show -μ p 1 * t + μ p 1 / 4 * t = -(3 * μ p 1 / 4) * t by ring,
        mul_comm])
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [ht.1, hμ1])) (norm_nonneg _))

end FoldExit.Geometry
