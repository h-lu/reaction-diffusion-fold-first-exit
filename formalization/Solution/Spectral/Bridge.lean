module

public import Solution.Spectral.BridgeRecon
public import Solution.Canard.I41Flow
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Spectral–Sobolev Equivalence Bridge & Smoothness of `F`, `G`

Completes the standalone spectral-coordinate equivalence bridge:
- `mulCL2`: bounded multiplication `C(K, ℝ) →L[ℝ] L²(K) →L[ℝ] L²(K)`
- `pointwise_eq_reconCLM`: `H¹` chain rule via Galerkin truncation
- `contDiffAt_pointwise_nat`, `contDiffAt_pointwise`, `contDiffAt_F`, `contDiffAt_G`:
  `C^k` and `C^∞` smoothness on `ℝ × X × X` via `I41.contDiffAt_nemytskii_nat`
- `isOpen_safe_nat`, `safe_of_regular_range`, `F_locallyLipschitz_of_safe2`, `G_locallyLipschitz_of_safe2`,
  `F_locallyLipschitz`, `G_locallyLipschitz`
- Exact derivative formulas `fderiv_F_u`, `fderiv_F_v`, `deriv_F_e`, `fderiv_G_u`, `fderiv_G_v`, `deriv_G_e`
- `fderiv_F_u_selfAdjoint`: `L²` self-adjointness of `D_u F` for every rank `n : ℕ`
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff
namespace FoldExit.Spectral

abbrev μK (p : Model) := volume.restrict (Ioc (-(p.L / 2)) (p.L / 2))

def clampK (p : Model) (hL : 0 < p.L) (x : ℝ) : domK p :=
  Set.projIcc (-(p.L / 2)) (p.L / 2) (by linarith) x

private lemma clampK_of_mem {p : Model} (hL : 0 < p.L) {x : ℝ} (hx : x ∈ domK p) :
    (clampK p hL x).val = x := by
  simp [clampK, Set.projIcc_of_mem (by linarith) hx]

private lemma continuous_clampK (p : Model) (hL : 0 < p.L) : Continuous (clampK p hL) :=
  continuous_projIcc (h := by linarith)

private lemma isOpen_contDiffAt_nat (r : Reaction) (k : ℕ) :
    IsOpen {z : ℝ × ℝ × ℝ | ContDiffAt ℝ k r z} := by
  rw [isOpen_iff_eventually]
  intro z hz
  have hz' : ContDiffAt ℝ (k : ℕ) r z := hz
  exact hz'.eventually (by simp)

private lemma isOpen_contDiffAt_one (r : Reaction) :
    IsOpen {z : ℝ × ℝ × ℝ | ContDiffAt ℝ 1 r z} := by
  simpa using isOpen_contDiffAt_nat r 1

private lemma continuous_react_curve {p : Model} (hL : 0 < p.L) (e : ℝ) (u v : X) :
    Continuous (fun x : ℝ => (value p u x, value p v x, e)) :=
  (continuous_value hL u).prodMk ((continuous_value hL v).prodMk continuous_const)

private lemma continuousOn_react_curve {p : Model} (hL : 0 < p.L) {r : Reaction} {e : ℝ} {u v : X}
    (hr : ∀ x ∈ domK p, ContinuousAt r (value p u x, value p v x, e)) :
    ContinuousOn (fun x => r (value p u x, value p v x, e)) (domK p) := by
  intro x hx
  have hc : ContinuousAt (fun t : ℝ => (value p u t, value p v t, e)) x :=
    (continuous_react_curve hL e u v).continuousAt
  exact (ContinuousAt.comp (f := fun t : ℝ => (value p u t, value p v t, e)) (hr x hx) hc).continuousWithinAt

/-! ### Bounded multiplication operator `mulCL2 : C(K, ℝ) →L[ℝ] L²(K) →L[ℝ] L²(K)` -/

private lemma memLp_mul_cont {p : Model} (hL : 0 < p.L) (φ : C(domK p, ℝ)) (g : L2K p) :
    MemLp (fun x => φ (clampK p hL x) * (g : ℝ → ℝ) x) 2 (μK p) := by
  have hφ_meas : AEStronglyMeasurable (fun x => φ (clampK p hL x)) (μK p) :=
    (φ.continuous.comp (continuous_clampK p hL)).aestronglyMeasurable
  exact ((Lp.memLp g).norm.const_mul ‖φ‖).mono' (hφ_meas.mul (Lp.memLp g).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ _) (abs_nonneg _))

private lemma norm_mul_cont_le {p : Model} (hL : 0 < p.L) (φ : C(domK p, ℝ)) (g : L2K p) :
    ‖(memLp_mul_cont hL φ g).toLp (fun x => φ (clampK p hL x) * (g : ℝ → ℝ) x)‖ ≤ ‖φ‖ * ‖g‖ := by
  have hsq : ‖(memLp_mul_cont hL φ g).toLp (fun x => φ (clampK p hL x) * (g : ℝ → ℝ) x)‖ ^ 2 ≤
      (‖φ‖ * ‖g‖) ^ 2 := by
    rw [norm_L2K_sq hL, mul_pow, norm_L2K_sq hL, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).integrable_sq)
      (((Lp.memLp g).integrable_sq).const_mul (‖φ‖ ^ 2)) ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont hL φ g)] with x hx
    rw [show (((memLp_mul_cont hL φ g).toLp _) : ℝ → ℝ) x = φ (clampK p hL x) * (g : ℝ → ℝ) x from hx,
      mul_pow, ← sq_abs (φ (clampK p hL x))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm φ _) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((memLp_mul_cont hL φ g).toLp _), mul_nonneg (norm_nonneg φ) (norm_nonneg g)]

@[no_expose] def mulCL2 (p : Model) (hL : 0 < p.L) : C(domK p, ℝ) →L[ℝ] L2K p →L[ℝ] L2K p :=
  LinearMap.mkContinuous₂
    { toFun := fun φ =>
        { toFun := fun g => (memLp_mul_cont hL φ g).toLp (fun x => φ (clampK p hL x) * (g : ℝ → ℝ) x)
          map_add' := fun g₁ g₂ => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont hL φ (g₁ + g₂)),
              Lp.coeFn_add ((memLp_mul_cont hL φ g₁).toLp _) ((memLp_mul_cont hL φ g₂).toLp _),
              MemLp.coeFn_toLp (memLp_mul_cont hL φ g₁),
              MemLp.coeFn_toLp (memLp_mul_cont hL φ g₂),
              Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
            simp only [h1, h2, Pi.add_apply, h3, h4, h5]; ring
          map_smul' := fun c g => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont hL φ (c • g)),
              Lp.coeFn_smul c ((memLp_mul_cont hL φ g).toLp _),
              MemLp.coeFn_toLp (memLp_mul_cont hL φ g),
              Lp.coeFn_smul c g] with x h1 h2 h3 h4
            simp only [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, RingHom.id_apply]; ring }
      map_add' := fun φ₁ φ₂ => by
        ext g : 1; apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont hL (φ₁ + φ₂) g),
          Lp.coeFn_add ((memLp_mul_cont hL φ₁ g).toLp _) ((memLp_mul_cont hL φ₂ g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_cont hL φ₁ g),
          MemLp.coeFn_toLp (memLp_mul_cont hL φ₂ g)] with x h1 h2 h3 h4
        change ((memLp_mul_cont hL (φ₁ + φ₂) g).toLp _ : ℝ → ℝ) x =
          (((memLp_mul_cont hL φ₁ g).toLp _ + (memLp_mul_cont hL φ₂ g).toLp _ : L2K p) : ℝ → ℝ) x
        rw [h1, h2, Pi.add_apply, h3, h4, ContinuousMap.add_apply]; ring
      map_smul' := fun c φ => by
        ext g : 1; apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_cont hL (c • φ) g),
          Lp.coeFn_smul c ((memLp_mul_cont hL φ g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_cont hL φ g)] with x h1 h2 h3
        change ((memLp_mul_cont hL (c • φ) g).toLp _ : ℝ → ℝ) x =
          ((c • (memLp_mul_cont hL φ g).toLp _ : L2K p) : ℝ → ℝ) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ContinuousMap.smul_apply, smul_eq_mul]; ring }
    1
    (fun φ g => by simpa [one_mul] using norm_mul_cont_le hL φ g)

lemma mulCL2_coeFn {p : Model} (hL : 0 < p.L) (φ : C(domK p, ℝ)) (g : L2K p) :
    ((mulCL2 p hL φ g : L2K p) : ℝ → ℝ) =ᵐ[μK p] fun x => φ (clampK p hL x) * (g : ℝ → ℝ) x :=
  MemLp.coeFn_toLp (memLp_mul_cont hL φ g)

lemma contDiff_mulCL2 (p : Model) (hL : 0 < p.L) :
    ContDiff ℝ ∞ (fun q : C(domK p, ℝ) × L2K p => mulCL2 p hL q.1 q.2) :=
  ((mulCL2 p hL).isBoundedBilinearMap.contDiff).of_le le_top

/-! ### Galerkin truncation convergence -/

lemma value_proj_eq (p : Model) (u : X) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    value p (proj N u) x = ∑ j ∈ Finset.range N, coef p u j * mode p j x := by
  unfold value
  have h0 : ∀ j ∉ Finset.range N, coef p (proj N u) j * mode p j x = 0 := fun j hj => by
    have hge : N ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj)
    simp [coef, proj_apply, show ¬(N = 0 ∨ j < N) by omega]
  rw [tsum_eq_sum h0]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : j < N := Finset.mem_range.mp hj
  simp [coef, proj_apply, hlt]

lemma hasDerivAt_value_proj (p : Model) (u : X) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    HasDerivAt (value p (proj N u)) (sinPartial p u N x) x := by
  have heq : value p (proj N u) = fun y => ∑ j ∈ Finset.range N, coef p u j * mode p j y :=
    funext (value_proj_eq p u hN)
  rw [heq]; unfold sinPartial
  exact HasDerivAt.fun_sum (u := Finset.range N) fun j _ =>
    ((hasDerivAt_mode p j x).const_mul (coef p u j)).congr_deriv (by ring)

lemma tendsto_proj (u : X) : Tendsto (fun N : ℕ => proj N u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs := (summable_sq u).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hs
  obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hn1 : n ≠ 0 := by omega
  have hsq : ‖proj n u - u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hsplit := (summable_sq u).sum_add_tsum_nat_add n
    have htail : ∑' j : ℕ, ((proj n u - u) j) ^ 2 = ∑' j : ℕ, (u (j + n)) ^ 2 := by
      have hsub : ∀ j : ℕ, ((proj n u - u) j) ^ 2 = if j < n then 0 else (u j) ^ 2 := fun j => by
        rw [lp.coeFn_sub, Pi.sub_apply, proj_apply]
        by_cases hj : j < n <;> simp [hn1, hj]
      simp_rw [hsub]
      have hs' : Summable fun j : ℕ => if j < n then (0 : ℝ) else (u j) ^ 2 :=
        (summable_sq u).of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      rw [← hs'.sum_add_tsum_nat_add n]
      have hsum0 : ∑ j ∈ Finset.range n, (if j < n then (0 : ℝ) else (u j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Finset.mem_range.mp hj]
      rw [hsum0, zero_add]
      exact tsum_congr fun j => by simp
    rw [htail]
    have hd := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  nlinarith [norm_nonneg (proj n u - u)]

private lemma tendsto_value_proj {p : Model} (hL : 0 < p.L) (u : X) (y : ℝ) :
    Tendsto (fun N : ℕ => value p (proj N u) y) atTop (𝓝 (value p u y)) := by
  let lm : X →ₗ[ℝ] ℝ :=
    { toFun := fun w : X => value p w y
      map_add' := fun a b => value_add hL a b y
      map_smul' := fun c a => by simpa [RingHom.id_apply, smul_eq_mul] using value_smul p c a y }
  have hev : Continuous (fun w : X => value p w y) :=
    (LinearMap.mkContinuous lm
      (Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹))
      (fun w => value_abs_le hL w y)).continuous
  exact (hev.tendsto u).comp (tendsto_proj u)

/-! ### Pairwise Sobolev embedding and Nemytskii `C^k` map -/

def pairValueCLM (p : Model) (hL : 0 < p.L) : X × X →L[ℝ] C(domK p, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun x => (valueCLM p hL q.1 x, valueCLM p hL q.2 x),
        (valueCLM p hL q.1).continuous.prodMk (valueCLM p hL q.2).continuous⟩
      map_add' := fun _ _ => by ext x <;> simp
      map_smul' := fun _ _ => by ext x <;> simp }
    ‖valueCLM p hL‖
    (fun q => by
      have := domK_nonempty p hL
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (valueCLM p hL)) (norm_nonneg q))).mpr fun x => ?_
      rw [Prod.norm_def]
      exact max_le
        (((valueCLM p hL q.1).norm_coe_le_norm x).trans
          (((valueCLM p hL).le_opNorm q.1).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))))
        (((valueCLM p hL q.2).norm_coe_le_norm x).trans
          (((valueCLM p hL).le_opNorm q.2).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))))

private def swapCLM : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ℝ × ℝ × ℝ :=
  ({ toFun := fun q => (q.2.1, q.2.2, q.1)
     invFun := fun q => (q.2.2, q.1, q.2.1)
     left_inv := fun ⟨_, _, _⟩ => rfl
     right_inv := fun ⟨_, _, _⟩ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (ℝ × (ℝ × ℝ)) ≃ₗ[ℝ] ℝ × ℝ × ℝ).toContinuousLinearEquiv

lemma isOpen_regular_nat (p : Model) (k : ℕ) :
    IsOpen {q : ℝ × ℝ × ℝ | ContDiffAt ℝ k p.H q ∧ ContDiffAt ℝ k p.g q} := by
  rw [isOpen_iff_eventually]
  intro q ⟨hH, hg⟩
  exact (hH.eventually (by simp)).and (hg.eventually (by simp))

private lemma isOpen_range_in {p : Model} (hL : 0 < p.L) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen {q : ℝ × X × X | ∀ x ∈ domK p, (value p q.2.1 x, value p q.2.2 x, q.1) ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hcov : ∀ x : domK p, ∃ ρ > (0 : ℝ),
      Metric.ball (value p q.2.1 x.val, value p q.2.2 x.val, q.1) ρ ⊆ U := fun x =>
    Metric.isOpen_iff.mp hU _ (hq x.val x.property)
  choose ρ hρ_pos hρ_sub using hcov
  have hcomp : IsCompact (Set.range fun x : domK p => (value p q.2.1 x.val, value p q.2.2 x.val, q.1)) :=
    isCompact_range (((valueCLM p hL q.2.1).continuous).prodMk
      (((valueCLM p hL q.2.2).continuous).prodMk continuous_const))
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
    (fun x : domK p => Metric.ball (value p q.2.1 x.val, value p q.2.2 x.val, q.1) (ρ x / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨x, hx⟩ => Set.mem_iUnion.mpr ⟨x, hx ▸ Metric.mem_ball_self (half_pos (hρ_pos x))⟩)
  have := domK_nonempty p hL
  obtain ⟨x₀⟩ := ‹Nonempty (domK p)›
  have hs_ne : s.Nonempty := by
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs ⟨x₀, rfl⟩); exact ⟨x, hx⟩
  set δ := s.inf' hs_ne (fun x => ρ x / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => half_pos (hρ_pos x)
  have hC_pos : 0 < ‖valueCLM p hL‖ + 1 := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds q (show 0 < δ / (‖valueCLM p hL‖ + 1) by positivity)) ?_
  intro q' hq' x hx
  obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.mp (hs ⟨⟨x, hx⟩, rfl⟩)
  have hd_val : ∀ u u' : X, |value p u' x - value p u x| ≤ ‖valueCLM p hL‖ * ‖u' - u‖ := fun u u' => by
    have h := (valueCLM p hL (u' - u)).norm_coe_le_norm ⟨x, hx⟩
    have hv_sub : value p (u' - u) x = value p u' x - value p u x := by
      rw [sub_eq_add_neg, value_add hL, show -u = (-1 : ℝ) • u by simp, value_smul]; ring
    calc |value p u' x - value p u x|
        = ‖(valueCLM p hL (u' - u)) ⟨x, hx⟩‖ := by
          change |value p u' x - value p u x| = |value p (u' - u) x|; rw [hv_sub]
      _ ≤ ‖valueCLM p hL (u' - u)‖ := h
      _ ≤ ‖valueCLM p hL‖ * ‖u' - u‖ := (valueCLM p hL).le_opNorm _
  have hdq : ‖q' - q‖ < δ / (‖valueCLM p hL‖ + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hq'
  have hd1 : dist (value p q'.2.1 x, value p q'.2.2 x, q'.1)
      (value p q.2.1 x, value p q.2.2 x, q.1) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    have he : |q'.1 - q.1| ≤ ‖q' - q‖ := by
      have := le_max_left ‖q'.1 - q.1‖ ‖q'.2 - q.2‖
      simp [Prod.norm_def, Real.norm_eq_abs]
    have hu : ‖q'.2.1 - q.2.1‖ ≤ ‖q' - q‖ := by
      have := (le_max_left ‖q'.2.1 - q.2.1‖ ‖q'.2.2 - q.2.2‖).trans (le_max_right ‖q'.1 - q.1‖ _)
      simp [Prod.norm_def]
    have hv : ‖q'.2.2 - q.2.2‖ ≤ ‖q' - q‖ := by
      have := (le_max_right ‖q'.2.1 - q.2.1‖ ‖q'.2.2 - q.2.2‖).trans (le_max_right ‖q'.1 - q.1‖ _)
      simp [Prod.norm_def]
    have hmul : (‖valueCLM p hL‖ + 1) * ‖q' - q‖ < δ := by
      have := (lt_div_iff₀ hC_pos).mp hdq; linarith
    have hcv : 0 ≤ ‖valueCLM p hL‖ := norm_nonneg (valueCLM p hL)
    exact max_lt ((hd_val q.2.1 q'.2.1).trans_lt (by nlinarith [norm_nonneg (q' - q)]))
      (max_lt ((hd_val q.2.2 q'.2.2).trans_lt (by nlinarith [norm_nonneg (q' - q)]))
        (by rw [Real.dist_eq]; nlinarith [norm_nonneg (q' - q)]))
  refine hρ_sub i ?_
  calc dist (value p q'.2.1 x, value p q'.2.2 x, q'.1) (value p q.2.1 i.val, value p q.2.2 i.val, q.1)
      ≤ dist (value p q'.2.1 x, value p q'.2.2 x, q'.1) (value p q.2.1 x, value p q.2.2 x, q.1) +
        dist (value p q.2.1 x, value p q.2.2 x, q.1) (value p q.2.1 i.val, value p q.2.2 i.val, q.1) :=
        dist_triangle _ _ _
    _ < δ + ρ i / 2 := add_lt_add hd1 hi_ball
    _ ≤ ρ i / 2 + ρ i / 2 := add_le_add_left (Finset.inf'_le (fun x => ρ x / 2) hi_mem) _
    _ = ρ i := add_halves _

lemma isOpen_safe_nat (p : Model) (hL : 0 < p.L) (k : ℕ) :
    IsOpen {q : ℝ × X × X | ∀ x ∈ domK p,
      ContDiffAt ℝ k p.H (value p q.2.1 x, value p q.2.2 x, q.1) ∧
      ContDiffAt ℝ k p.g (value p q.2.1 x, value p q.2.2 x, q.1)} :=
  isOpen_range_in hL (isOpen_regular_nat p k)

/-- Total continuous-map evaluation of a reaction `r` (falls back to `0` off the continuous domain). -/
def reactMap (p : Model) (_hL : 0 < p.L) (r : Reaction) (q : ℝ × X × X) : C(domK p, ℝ) :=
  if h : Continuous (fun x : domK p => r (value p q.2.1 x.val, value p q.2.2 x.val, q.1))
  then ⟨fun x => r (value p q.2.1 x.val, value p q.2.2 x.val, q.1), h⟩
  else 0

private lemma reactMap_apply {p : Model} (hL : 0 < p.L) {r : Reaction} {q : ℝ × X × X}
    (hr : ∀ x ∈ domK p, ContinuousAt r (value p q.2.1 x, value p q.2.2 x, q.1)) (x : domK p) :
    reactMap p hL r q x = r (value p q.2.1 x.val, value p q.2.2 x.val, q.1) := by
  have hc : Continuous (fun t : domK p => r (value p q.2.1 t.val, value p q.2.2 t.val, q.1)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun s : domK p => (value p q.2.1 s.val, value p q.2.2 s.val, q.1))
        (hr t.val t.property)
        ((continuous_react_curve hL q.1 q.2.1 q.2.2).comp continuous_subtype_val).continuousAt
  simp [reactMap, hc]

private lemma reactMap_apply_clampK {p : Model} (hL : 0 < p.L) {r : Reaction} {e : ℝ} {u v : X}
    (hr : ∀ x ∈ domK p, ContinuousAt r (value p u x, value p v x, e)) {t : ℝ} (ht : t ∈ domK p) :
    reactMap p hL r (e, u, v) (clampK p hL t) = r (value p u t, value p v t, e) := by
  have h := reactMap_apply hL (q := (e, u, v)) hr (clampK p hL t)
  rwa [clampK_of_mem hL ht] at h

private lemma contDiffAt_reactMap_nat {p : Model} (hL : 0 < p.L) {r : Reaction} (k : ℕ)
    {q₀ : ℝ × X × X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ k r (value p q₀.2.1 x, value p q₀.2.2 x, q₀.1)) :
    ContDiffAt ℝ k (reactMap p hL r) q₀ := by
  have : Nonempty (domK p) := domK_nonempty p hL
  let f : ℝ × (ℝ × ℝ) → ℝ := fun z => r (swapCLM z)
  let G : ℝ × C(domK p, ℝ × ℝ) → C(domK p, ℝ) := fun z =>
    if h : Continuous (fun t : domK p => f (z.1, z.2 t))
    then ⟨fun t => f (z.1, z.2 t), h⟩
    else 0
  let L : ℝ × X × X →L[ℝ] ℝ × C(domK p, ℝ × ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (pairValueCLM p hL)
  have hcomp : reactMap p hL r = G ∘ L := by
    funext q; simp only [Function.comp_apply, reactMap, G, L, f, swapCLM]; rfl
  have hf_cd : ∀ t : domK p, ContDiffAt ℝ k f ((L q₀).1, (L q₀).2 t) := fun t => by
    have hsw : ContDiffAt ℝ (k : WithTop ℕ∞) (fun z : ℝ × (ℝ × ℝ) => swapCLM z) ((L q₀).1, (L q₀).2 t) :=
      swapCLM.toContinuousLinearMap.contDiff.contDiffAt.of_le le_top
    exact ContDiffAt.comp (g := r) ((L q₀).1, (L q₀).2 t) (hr t.val t.property) hsw
  have hU_open := isOpen_contDiffAt_nat r k
  have hG_ev : ∀ᶠ z in 𝓝 (L q₀), ∀ t : domK p, G z t = f (z.1, z.2 t) := by
    have hcov : ∀ t : domK p, ∃ ρ > (0 : ℝ),
        Metric.ball (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1) ρ ⊆
          {z | ContDiffAt ℝ k r z} := fun t =>
      Metric.isOpen_iff.mp hU_open _ (hr t.val t.property)
    choose ρ hρ_pos hρ_sub using hcov
    have hcp : IsCompact (Set.range fun t : domK p => (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1)) :=
      isCompact_range ((continuous_react_curve hL q₀.1 q₀.2.1 q₀.2.2).comp continuous_subtype_val)
    obtain ⟨s, hs⟩ := hcp.elim_finite_subcover
      (fun t : domK p => Metric.ball (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1) (ρ t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.mpr ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hρ_pos t))⟩)
    obtain ⟨t₀⟩ := ‹Nonempty (domK p)›
    have hs_ne : s.Nonempty := by
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hs ⟨t₀, rfl⟩); exact ⟨t, ht⟩
    set δ := s.inf' hs_ne (fun t => ρ t / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun t _ => half_pos (hρ_pos t)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (L q₀) hδ) fun z hz => ?_
    have hz_c : Continuous (fun t : domK p => f (z.1, z.2 t)) :=
      continuous_iff_continuousAt.mpr fun t => by
        obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.mp (hs ⟨t, rfl⟩)
        have hd : dist ((z.2 t).1, (z.2 t).2, z.1) (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1) < δ := by
          have hz' : dist z (L q₀) < δ := hz
          rw [Prod.dist_eq] at hz'
          rw [Prod.dist_eq, Prod.dist_eq]
          have hpair : dist (z.2 t) ((L q₀).2 t) < δ :=
            (ContinuousMap.dist_apply_le_dist t).trans_lt (lt_of_le_of_lt (le_max_right _ _) hz')
          rw [Prod.dist_eq] at hpair
          exact max_lt (lt_of_le_of_lt (le_max_left _ _) hpair)
            (max_lt (lt_of_le_of_lt (le_max_right _ _) hpair) (lt_of_le_of_lt (le_max_left _ _) hz'))
        have hmem : ((z.2 t).1, (z.2 t).2, z.1) ∈ Metric.ball (value p q₀.2.1 i.val, value p q₀.2.2 i.val, q₀.1) (ρ i) := by
          calc _ ≤ dist ((z.2 t).1, (z.2 t).2, z.1) (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1) +
                   dist (value p q₀.2.1 t.val, value p q₀.2.2 t.val, q₀.1) (value p q₀.2.1 i.val, value p q₀.2.2 i.val, q₀.1) :=
                   dist_triangle _ _ _
            _ < δ + ρ i / 2 := add_lt_add hd hi_ball
            _ ≤ ρ i / 2 + ρ i / 2 := add_le_add_left (Finset.inf'_le (fun t => ρ t / 2) hi_mem) _
            _ = ρ i := add_halves _
        have hrc : ContDiffAt ℝ k r ((z.2 t).1, (z.2 t).2, z.1) := hρ_sub i hmem
        have hsw_c : ContinuousAt (fun s : domK p => ((z.2 s).1, (z.2 s).2, z.1)) t :=
          ((continuous_fst.comp z.2.continuous).prodMk
            ((continuous_snd.comp z.2.continuous).prodMk continuous_const)).continuousAt
        exact ContinuousAt.comp (f := fun s : domK p => ((z.2 s).1, (z.2 s).2, z.1)) hrc.continuousAt hsw_c
    intro t; simp [G, hz_c]
  rw [hcomp]
  exact (I41.contDiffAt_nemytskii_nat k G f (L q₀).1 (L q₀).2 hf_cd hG_ev).comp q₀ L.contDiff.contDiffAt

/-! ### `H¹` chain rule via Galerkin truncation -/

def d1 (r : Reaction) (z : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ r z (1, 0, 0)
def d2 (r : Reaction) (z : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ r z (0, 1, 0)
def d3 (r : Reaction) (z : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ r z (0, 0, 1)

private lemma contDiffAt_d1 {r : Reaction} {z : ℝ × ℝ × ℝ} {k : ℕ}
    (hr : ContDiffAt ℝ (k + 1 : ℕ) r z) : ContDiffAt ℝ k (d1 r) z :=
  (hr.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma contDiffAt_d2 {r : Reaction} {z : ℝ × ℝ × ℝ} {k : ℕ}
    (hr : ContDiffAt ℝ (k + 1 : ℕ) r z) : ContDiffAt ℝ k (d2 r) z :=
  (hr.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma contDiffAt_d3 {r : Reaction} {z : ℝ × ℝ × ℝ} {k : ℕ}
    (hr : ContDiffAt ℝ (k + 1 : ℕ) r z) : ContDiffAt ℝ k (d3 r) z :=
  (hr.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

def reactDerivL2 (p : Model) (hL : 0 < p.L) (r : Reaction) (q : ℝ × X × X) : L2K p :=
  mulCL2 p hL (reactMap p hL (d1 r) q) (weakDerivCLM p hL q.2.1) +
  mulCL2 p hL (reactMap p hL (d2 r) q) (weakDerivCLM p hL q.2.2)

private lemma tendsto_sinPartialL2_clm {p : Model} (hL : 0 < p.L) (u : X) :
    Tendsto (sinPartialL2 p hL u) atTop (𝓝 (weakDerivCLM p hL u)) :=
  tendsto_sinPartialL2 p hL u

private lemma galerkin_ftc_N {p : Model} (hL : 0 < p.L) {r : Reaction} {e x : ℝ} {u v : X}
    (hx : x ∈ domK p) {N : ℕ} (hN1 : 1 ≤ N)
    (hNreg : ∀ t ∈ domK p, ContDiffAt ℝ 1 r (value p (proj N u) t, value p (proj N v) t, e)) :
    let gN : L2K p :=
      mulCL2 p hL (reactMap p hL (d1 r) (e, proj N u, proj N v)) (sinPartialL2 p hL u N) +
      mulCL2 p hL (reactMap p hL (d2 r) (e, proj N u, proj N v)) (sinPartialL2 p hL v N)
    r (value p (proj N u) x, value p (proj N v) x, e) -
      r (value p (proj N u) (-(p.L / 2)), value p (proj N v) (-(p.L / 2)), e) =
    ∫ t in -(p.L / 2)..x, (gN : ℝ → ℝ) t := by
  intro gN
  let φ₁ := reactMap p hL (d1 r) (e, proj N u, proj N v)
  let φ₂ := reactMap p hL (d2 r) (e, proj N u, proj N v)
  let s₁ := sinPartialL2 p hL u N
  let s₂ := sinPartialL2 p hL v N
  have hd1_c : ∀ t ∈ domK p, ContinuousAt (d1 r) (value p (proj N u) t, value p (proj N v) t, e) :=
    fun t ht => (contDiffAt_d1 (k := 0) (by simpa using hNreg t ht)).continuousAt
  have hd2_c : ∀ t ∈ domK p, ContinuousAt (d2 r) (value p (proj N u) t, value p (proj N v) t, e) :=
    fun t ht => (contDiffAt_d2 (k := 0) (by simpa using hNreg t ht)).continuousAt
  have hae_gN : ((mulCL2 p hL φ₁ s₁ + mulCL2 p hL φ₂ s₂ : L2K p) : ℝ → ℝ) =ᵐ[μK p] fun t =>
      d1 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p u N t +
      d2 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p v N t := by
    filter_upwards [Lp.coeFn_add (mulCL2 p hL φ₁ s₁) (mulCL2 p hL φ₂ s₂),
      mulCL2_coeFn hL φ₁ s₁, mulCL2_coeFn hL φ₂ s₂,
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (a := -(p.L / 2)) (b := p.L / 2)
        (continuous_sinPartial p u N).continuousOn),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Ioc (a := -(p.L / 2)) (b := p.L / 2)
        (continuous_sinPartial p v N).continuousOn),
      ae_restrict_mem measurableSet_Ioc] with t hadd hm1 hm2 hu hv htm
    have hdom : t ∈ domK p := Ioc_subset_Icc_self htm
    have hp1 : φ₁ (clampK p hL t) = d1 r (value p (proj N u) t, value p (proj N v) t, e) :=
      reactMap_apply_clampK hL hd1_c hdom
    have hp2 : φ₂ (clampK p hL t) = d2 r (value p (proj N u) t, value p (proj N v) t, e) :=
      reactMap_apply_clampK hL hd2_c hdom
    have hs1 : (s₁ : ℝ → ℝ) t = sinPartial p u N t := hu
    have hs2 : (s₂ : ℝ → ℝ) t = sinPartial p v N t := hv
    rw [hadd, Pi.add_apply, hm1, hm2, hp1, hp2, hs1, hs2]
  have hsub : Ioc (-(p.L / 2)) x ⊆ Ioc (-(p.L / 2)) (p.L / 2) := Ioc_subset_Ioc_right hx.2
  have hreq : ∫ t in -(p.L / 2)..x, (gN : ℝ → ℝ) t =
      ∫ t in -(p.L / 2)..x,
        (d1 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p u N t +
         d2 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p v N t) := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    exact integral_congr_ae (hae_gN.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl)))
  rw [hreq]
  have hd : ∀ t ∈ uIcc (-(p.L / 2)) x,
      HasDerivAt (fun s => r (value p (proj N u) s, value p (proj N v) s, e))
        (d1 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p u N t +
         d2 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p v N t) t := fun t ht => by
    rw [uIcc_of_le hx.1] at ht
    have hfd := (hNreg t ⟨ht.1, ht.2.trans hx.2⟩).differentiableAt_one.hasFDerivAt
    have hcurve := (hasDerivAt_value_proj p u hN1 t).prodMk
      ((hasDerivAt_value_proj p v hN1 t).prodMk (hasDerivAt_const t e))
    refine (hfd.comp_hasDerivAt t hcurve).congr_deriv ?_
    have hdec : (sinPartial p u N t, sinPartial p v N t, (0 : ℝ)) =
        sinPartial p u N t • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        sinPartial p v N t • ((0, 1, 0) : ℝ × ℝ × ℝ) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul]; simp [d1, d2, smul_eq_mul]; ring
  have hc : ContinuousOn (fun t =>
      d1 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p u N t +
      d2 r (value p (proj N u) t, value p (proj N v) t, e) * sinPartial p v N t) (domK p) :=
    ((continuousOn_react_curve hL hd1_c).mul (continuous_sinPartial p u N).continuousOn).add
      ((continuousOn_react_curve hL hd2_c).mul (continuous_sinPartial p v N).continuousOn)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.mono (by rw [uIcc_of_le hx.1]; exact fun t ht => ⟨ht.1, ht.2.trans hx.2⟩)).intervalIntegrable)).symm

private lemma tendsto_integral_L2K {p : Model} (hL : 0 < p.L) {x : ℝ} (hx : x ∈ domK p)
    {gN : ℕ → L2K p} {g : L2K p} (hg : Tendsto gN atTop (𝓝 g)) :
    Tendsto (fun N => ∫ t in -(p.L / 2)..x, (gN N : ℝ → ℝ) t)
      atTop (𝓝 (∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / (Real.sqrt p.L + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hsub : uIoc (-(p.L / 2)) x ⊆ Ioc (-(p.L / 2)) (p.L / 2) := by
    rw [uIoc_of_le hx.1]; exact Ioc_subset_Ioc_right hx.2
  have hii : ∀ h : L2K p, IntervalIntegrable (h : ℝ → ℝ) volume (-(p.L / 2)) x := fun h => by
    have hint : IntegrableOn (h : ℝ → ℝ) (Ioc (-(p.L / 2)) (p.L / 2)) volume :=
      (Lp.memLp h).integrable one_le_two
    rw [intervalIntegrable_iff]; exact hint.mono_set hsub
  rw [← intervalIntegral.integral_sub (hii _) (hii _)]
  have hae : (fun t => (gN n : ℝ → ℝ) t - (g : ℝ → ℝ) t) =ᵐ[volume.restrict (uIoc (-(p.L / 2)) x)]
      ((gN n - g : L2K p) : ℝ → ℝ) :=
    ((Lp.coeFn_sub (gN n) g).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))).mono fun t ht => ht.symm
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
  have hd := abs_integral_L2K_le hL ⟨le_rfl, by linarith⟩ hx (gN n - g)
  have hn_bd : ‖gN n - g‖ < ε / (Real.sqrt p.L + 1) := by simpa [dist_eq_norm] using hN n hn
  have hmul : (Real.sqrt p.L + 1) * (ε / (Real.sqrt p.L + 1)) = ε := by field_simp
  have hsL : 0 < Real.sqrt p.L := Real.sqrt_pos_of_pos hL
  calc |∫ t in -(p.L / 2)..x, ((gN n - g : L2K p) : ℝ → ℝ) t|
      ≤ Real.sqrt p.L * ‖gN n - g‖ := hd
    _ < Real.sqrt p.L * (ε / (Real.sqrt p.L + 1)) := mul_lt_mul_of_pos_left hn_bd hsL
    _ < (Real.sqrt p.L + 1) * (ε / (Real.sqrt p.L + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := hmul

theorem pointwise_eq_reconCLM {p : Model} (hL : 0 < p.L) {r : Reaction} {e : ℝ} {u v : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p u x, value p v x, e)) :
    Memℓp (pointwise p r e u v) 2 ∧
    bundle (pointwise p r e u v) =
      reconCLM p hL (reactMap p hL r (e, u, v), reactDerivL2 p hL r (e, u, v)) := by
  let q₀ : ℝ × X × X := (e, u, v)
  let w := reactMap p hL r q₀
  let g := reactDerivL2 p hL r q₀
  have ht_q : Tendsto (fun N : ℕ => (e, proj N u, proj N v)) atTop (𝓝 q₀) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_proj u).prodMk_nhds (tendsto_proj v))
  have hev_reg : ∀ᶠ N in atTop, 1 ≤ N ∧
      ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p (proj N u) x, value p (proj N v) x, e) :=
    (eventually_ge_atTop 1).and (ht_q.eventually ((isOpen_range_in hL (isOpen_contDiffAt_one r)).mem_nhds hr))
  have hr1_c : ContinuousAt (reactMap p hL (d1 r)) q₀ :=
    (contDiffAt_reactMap_nat hL 0 fun x hx => contDiffAt_d1 (k := 0) (by simpa using hr x hx)).continuousAt
  have hr2_c : ContinuousAt (reactMap p hL (d2 r)) q₀ :=
    (contDiffAt_reactMap_nat hL 0 fun x hx => contDiffAt_d2 (k := 0) (by simpa using hr x hx)).continuousAt
  let gN : ℕ → L2K p := fun N =>
    mulCL2 p hL (reactMap p hL (d1 r) (e, proj N u, proj N v)) (sinPartialL2 p hL u N) +
    mulCL2 p hL (reactMap p hL (d2 r) (e, proj N u, proj N v)) (sinPartialL2 p hL v N)
  have hgN_tend : Tendsto gN atTop (𝓝 g) := by
    have hmul_t : ∀ {φN : ℕ → C(domK p, ℝ)} {φ₀ : C(domK p, ℝ)} {aN : ℕ → L2K p} {a₀ : L2K p},
        Tendsto φN atTop (𝓝 φ₀) → Tendsto aN atTop (𝓝 a₀) →
        Tendsto (fun N => mulCL2 p hL (φN N) (aN N)) atTop (𝓝 (mulCL2 p hL φ₀ a₀)) :=
      fun {φN φ₀ aN a₀} hφ ha => by
        rw [Metric.tendsto_atTop] at hφ ha ⊢
        intro ε hε
        obtain ⟨N1, hN1⟩ := hφ (min 1 (ε / (2 * (‖a₀‖ + 1)))) (by positivity)
        obtain ⟨N2, hN2⟩ := ha (ε / (2 * (‖φ₀‖ + 1))) (by positivity)
        refine ⟨max N1 N2, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have hdφ : ‖φN n - φ₀‖ < min 1 (ε / (2 * (‖a₀‖ + 1))) := by
          simpa [dist_eq_norm] using hN1 n (le_of_max_le_left hn)
        have hda : ‖aN n - a₀‖ < ε / (2 * (‖φ₀‖ + 1)) := by
          simpa [dist_eq_norm] using hN2 n (le_of_max_le_right hn)
        have hsplit : mulCL2 p hL (φN n) (aN n) - mulCL2 p hL φ₀ a₀ =
            mulCL2 p hL (φN n - φ₀) a₀ + mulCL2 p hL (φ₀ + (φN n - φ₀)) (aN n - a₀) := by
          simp only [map_add, map_sub, add_apply, sub_apply]
          abel
        have hn_φ : ‖φ₀ + (φN n - φ₀)‖ ≤ ‖φ₀‖ + 1 :=
          (norm_add_le _ _).trans (add_le_add_right (hdφ.le.trans (min_le_left _ _)) _)
        have h1 : ‖mulCL2 p hL (φN n - φ₀) a₀‖ ≤ ‖φN n - φ₀‖ * ‖a₀‖ := norm_mul_cont_le hL _ _
        have h2 : ‖mulCL2 p hL (φ₀ + (φN n - φ₀)) (aN n - a₀)‖ ≤ (‖φ₀‖ + 1) * ‖aN n - a₀‖ :=
          (norm_mul_cont_le hL _ _).trans (mul_le_mul_of_nonneg_right hn_φ (norm_nonneg _))
        have hbd1 : ‖φN n - φ₀‖ * ‖a₀‖ < ε / 2 := by
          have : ‖φN n - φ₀‖ < ε / (2 * (‖a₀‖ + 1)) := lt_of_lt_of_le hdφ (min_le_right _ _)
          have hmul : (‖a₀‖ + 1) * (ε / (2 * (‖a₀‖ + 1))) = ε / 2 := by field_simp
          nlinarith [norm_nonneg a₀, norm_nonneg (φN n - φ₀)]
        have hbd2 : (‖φ₀‖ + 1) * ‖aN n - a₀‖ < ε / 2 := by
          have hmul : (‖φ₀‖ + 1) * (ε / (2 * (‖φ₀‖ + 1))) = ε / 2 := by field_simp
          nlinarith [norm_nonneg φ₀, norm_nonneg (aN n - a₀)]
        rw [hsplit]
        exact (norm_add_le _ _).trans_lt (by linarith)
    exact (hmul_t (hr1_c.tendsto.comp ht_q) (tendsto_sinPartialL2_clm hL u)).add
      (hmul_t (hr2_c.tendsto.comp ht_q) (tendsto_sinPartialL2_clm hL v))
  have hftc : ∀ x ∈ domK p,
      w (clampK p hL x) - w ⟨-(p.L / 2), le_rfl, by linarith⟩ =
        ∫ t in -(p.L / 2)..x, (g : ℝ → ℝ) t := fun x hx => by
    have hwx : w (clampK p hL x) = r (value p u x, value p v x, e) :=
      reactMap_apply_clampK hL (fun t ht => (hr t ht).continuousAt) hx
    have hwa : w ⟨-(p.L / 2), le_rfl, by linarith⟩ =
        r (value p u (-(p.L / 2)), value p v (-(p.L / 2)), e) :=
      reactMap_apply hL (q := (e, u, v)) (fun t ht => (hr t ht).continuousAt) _
    have hL_tend : Tendsto (fun N =>
        r (value p (proj N u) x, value p (proj N v) x, e) -
        r (value p (proj N u) (-(p.L / 2)), value p (proj N v) (-(p.L / 2)), e))
        atTop (𝓝 (w (clampK p hL x) - w ⟨-(p.L / 2), le_rfl, by linarith⟩)) := by
      rw [hwx, hwa]
      have hpt : ∀ y, Tendsto (fun N => (value p (proj N u) y, value p (proj N v) y, e)) atTop
          (𝓝 (value p u y, value p v y, e)) := fun y =>
        (tendsto_value_proj hL u y).prodMk_nhds ((tendsto_value_proj hL v y).prodMk_nhds tendsto_const_nhds)
      exact ((hr x hx).continuousAt.tendsto.comp (hpt x)).sub
        ((hr (-(p.L / 2)) ⟨le_rfl, by linarith⟩).continuousAt.tendsto.comp (hpt _))
    have hftc_N : ∀ᶠ N in atTop,
        r (value p (proj N u) x, value p (proj N v) x, e) -
        r (value p (proj N u) (-(p.L / 2)), value p (proj N v) (-(p.L / 2)), e) =
        ∫ t in -(p.L / 2)..x, (gN N : ℝ → ℝ) t :=
      hev_reg.mono fun _ ⟨hN1, hNreg⟩ => galerkin_ftc_N hL hx hN1 hNreg
    exact tendsto_nhds_unique hL_tend ((tendsto_integral_L2K hL hx hgN_tend).congr' (hftc_N.mono fun _ h => h.symm))
  have hae_w : analysis p (fun x => w (clampK p hL x)) = pointwise p r e u v := by
    funext j; unfold analysis pointwise; congr 1; congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [reactMap_apply_clampK hL (fun s hs => (hr s hs).continuousAt) ht]
  have hres := analysis_eq_reconCLM hL hftc
  dsimp only at hres
  change Memℓp (analysis p fun x => w (clampK p hL x)) 2 ∧
    bundle (analysis p fun x => w (clampK p hL x)) = reconCLM p hL (w, g) at hres
  rw [hae_w] at hres
  exact hres

/-! ### `C^k` / `C^∞` smoothness, `safe`, and local Lipschitzness of `F`, `G` -/

theorem contDiffAt_pointwise_nat {p : Model} (hL : 0 < p.L) {r : Reaction} (k : ℕ)
    {e : ℝ} {u v : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ (k + 1 : ℕ) r (value p u x, value p v x, e)) :
    ContDiffAt ℝ k (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) (e, u, v) := by
  let q₀ : ℝ × X × X := (e, u, v)
  have hev : (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) =ᶠ[𝓝 q₀]
      fun q => reconCLM p hL (reactMap p hL r q, reactDerivL2 p hL r q) := by
    have hmem1 : ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p q₀.2.1 x, value p q₀.2.2 x, q₀.1) :=
      fun x hx => (hr x hx).of_le (by norm_cast; omega)
    filter_upwards [(isOpen_range_in hL (isOpen_contDiffAt_one r)).mem_nhds hmem1] with q hq
    exact (pointwise_eq_reconCLM hL hq).2
  have hw : ContDiffAt ℝ k (reactMap p hL r) q₀ :=
    contDiffAt_reactMap_nat hL k fun x hx => (hr x hx).of_le (by norm_cast; omega)
  have hr1 : ContDiffAt ℝ k (reactMap p hL (d1 r)) q₀ :=
    contDiffAt_reactMap_nat hL k fun x hx => contDiffAt_d1 (hr x hx)
  have hr2 : ContDiffAt ℝ k (reactMap p hL (d2 r)) q₀ :=
    contDiffAt_reactMap_nat hL k fun x hx => contDiffAt_d2 (hr x hx)
  have hwd1 : ContDiffAt ℝ k (fun q : ℝ × X × X => weakDerivCLM p hL q.2.1) q₀ :=
    ((weakDerivCLM p hL).comp ((ContinuousLinearMap.fst ℝ X X).comp
      (ContinuousLinearMap.snd ℝ ℝ (X × X)))).contDiff.contDiffAt
  have hwd2 : ContDiffAt ℝ k (fun q : ℝ × X × X => weakDerivCLM p hL q.2.2) q₀ :=
    ((weakDerivCLM p hL).comp ((ContinuousLinearMap.snd ℝ X X).comp
      (ContinuousLinearMap.snd ℝ ℝ (X × X)))).contDiff.contDiffAt
  have hbil : ContDiff ℝ k (fun q : C(domK p, ℝ) × L2K p => mulCL2 p hL q.1 q.2) :=
    (contDiff_mulCL2 p hL).of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)
  have hd : ContDiffAt ℝ k (reactDerivL2 p hL r) q₀ :=
    (hbil.contDiffAt.comp q₀ (hr1.prodMk hwd1)).add (hbil.contDiffAt.comp q₀ (hr2.prodMk hwd2))
  exact ((((reconCLM p hL).contDiff.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).contDiffAt).comp q₀
    (hw.prodMk hd)).congr_of_eventuallyEq hev

theorem contDiffAt_pointwise {p : Model} (hL : 0 < p.L) {r : Reaction} {e : ℝ} {u v : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) (e, u, v) := by
  rw [contDiffAt_infty]
  intro k
  exact contDiffAt_pointwise_nat hL k fun x hx =>
    (hr x hx).of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)

theorem contDiffAt_f_reaction_nat {p : Model} {z : ℝ × ℝ × ℝ} {k : ℕ}
    (hH : ContDiffAt ℝ k p.H z) : ContDiffAt ℝ k p.f z := by
  have h1 : ContDiffAt ℝ k (fun w : ℝ × ℝ × ℝ => w.1 ^ 2 - w.2.1) z :=
    ((contDiff_fst.pow 2).sub (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact h1.add hH

theorem contDiffAt_f_reaction {p : Model} {z : ℝ × ℝ × ℝ}
    (hH : ContDiffAt ℝ ∞ p.H z) : ContDiffAt ℝ ∞ p.f z := by
  rw [contDiffAt_infty]; intro k
  exact contDiffAt_f_reaction_nat (hH.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞))

theorem safe_of_regular_range {p : Model} (hL : 0 < p.L) {e : ℝ} {u v : X}
    (hreg : ∀ x ∈ domK p, regular p (value p u x, value p v x, e)) : safe p e u v :=
  ⟨hreg,
    (pointwise_eq_reconCLM hL fun x hx => (contDiffAt_f_reaction (hreg x hx).1).of_le (by simp)).1,
    (pointwise_eq_reconCLM hL fun x hx => (hreg x hx).2.of_le (by simp)).1⟩

theorem contDiffAt_F_nat {p : Model} (hL : 0 < p.L) (n k : ℕ) {e : ℝ} {u v : X}
    (hH : ∀ x ∈ domK p, ContDiffAt ℝ (k + 1 : ℕ) p.H (value p u x, value p v x, e)) :
    ContDiffAt ℝ k (fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2) (e, u, v) := by
  have hpt := contDiffAt_pointwise_nat hL k fun x hx => contDiffAt_f_reaction_nat (hH x hx)
  have hproj : (fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2) =
      fun q => projCLM n (bundle (pointwise p p.f q.1 q.2.1 q.2.2)) := by
    funext q; exact (projCLM_eq_proj n _).symm
  rw [hproj]
  exact ((projCLM n).contDiff.contDiffAt.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).comp _ hpt

theorem contDiffAt_G_nat {p : Model} (hL : 0 < p.L) (n k : ℕ) {e : ℝ} {u v : X}
    (hg : ∀ x ∈ domK p, ContDiffAt ℝ (k + 1 : ℕ) p.g (value p u x, value p v x, e)) :
    ContDiffAt ℝ k (fun q : ℝ × X × X => G p n q.1 q.2.1 q.2.2) (e, u, v) := by
  have hpt := contDiffAt_pointwise_nat hL k hg
  have heq : (fun q : ℝ × X × X => G p n q.1 q.2.1 q.2.2) =
      fun q => flat (-1) + projCLM n (QCLM (bundle (pointwise p p.g q.1 q.2.1 q.2.2))) := by
    funext q; unfold G; rw [QCLM_eq_Q, projCLM_eq_proj]
  rw [heq]
  exact contDiffAt_const.add
    ((((projCLM n).comp QCLM).contDiff.contDiffAt.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).comp _ hpt)

theorem contDiffAt_F {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2) (e, u, v) := by
  rw [contDiffAt_infty]; intro k
  exact contDiffAt_F_nat hL n k fun x hx => (hs.1 x hx).1.of_le (by simp)

theorem contDiffAt_G {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X × X => G p n q.1 q.2.1 q.2.2) (e, u, v) := by
  rw [contDiffAt_infty]; intro k
  exact contDiffAt_G_nat hL n k fun x hx => (hs.1 x hx).2.of_le (by simp)

theorem F_locallyLipschitz_of_safe2 {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X}
    (hH : ∀ x ∈ domK p, ContDiffAt ℝ 2 p.H (value p u x, value p v x, e)) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (u, v),
      LipschitzOnWith K (fun q : X × X => F p n e q.1 q.2) U := by
  have hcd := (contDiffAt_F_nat hL n 1 (by simpa using hH)).comp (u, v)
    ((contDiffAt_const (c := e)).prodMk contDiffAt_id)
  exact hcd.exists_lipschitzOnWith

theorem G_locallyLipschitz_of_safe2 {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X}
    (hg : ∀ x ∈ domK p, ContDiffAt ℝ 2 p.g (value p u x, value p v x, e)) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (u, v),
      LipschitzOnWith K (fun q : X × X => G p n e q.1 q.2) U := by
  have hcd := (contDiffAt_G_nat hL n 1 (by simpa using hg)).comp (u, v)
    ((contDiffAt_const (c := e)).prodMk contDiffAt_id)
  exact hcd.exists_lipschitzOnWith

theorem F_locallyLipschitz {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (u, v),
      LipschitzOnWith K (fun q : X × X => F p n e q.1 q.2) U :=
  F_locallyLipschitz_of_safe2 hL n fun x hx => (hs.1 x hx).1.of_le (by simp)

theorem G_locallyLipschitz {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (u, v),
      LipschitzOnWith K (fun q : X × X => G p n e q.1 q.2) U :=
  G_locallyLipschitz_of_safe2 hL n fun x hx => (hs.1 x hx).2.of_le (by simp)

theorem F_locallyLipschitz_joint {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (e, u, v),
      LipschitzOnWith K (fun q : ℝ × X × X => F p n q.1 q.2.1 q.2.2) U :=
  ((contDiffAt_F hL n hs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith

theorem G_locallyLipschitz_joint {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 (e, u, v),
      LipschitzOnWith K (fun q : ℝ × X × X => G p n q.1 q.2.1 q.2.2) U :=
  ((contDiffAt_G hL n hs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith

/-! ### Exact coordinate-verified derivative formulas -/

private def coordCLM (j : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => u j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by
      change |u j| ≤ 1 * ‖u‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (2 : ENNReal) ≠ 0) u j)

theorem hasDerivAt_pointwise_coord {p : Model} (hL : 0 < p.L) {r : Reaction}
    {e δe : ℝ} {u v δu δv : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p u x, value p v x, e)) (j : ℕ) :
    HasDerivAt (fun t : ℝ => bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv)) j)
      (analysis p (fun x => fderiv ℝ r (value p u x, value p v x, e)
        (value p δu x, value p δv x, δe)) j) 0 := by
  let q₀ : ℝ × X × X := (e, u, v)
  let δq : ℝ × X × X := (δe, δu, δv)
  have hline_c : Continuous (fun t : ℝ => q₀ + t • δq) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht0 : Tendsto (fun t : ℝ => q₀ + t • δq) (𝓝 0) (𝓝 q₀) := by
    simpa [q₀] using hline_c.tendsto 0
  have hev_open := ht0.eventually ((isOpen_range_in hL (isOpen_contDiffAt_one r)).mem_nhds hr)
  have hev_mem : ∀ᶠ t in 𝓝 (0 : ℝ),
      bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv)) j =
      Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
        r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x) / p.L :=
    hev_open.mono fun t ht => by
      have ht' : ∀ x ∈ domK p, ContDiffAt ℝ 1 r
          (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) := by
        simpa [q₀, δq, mul_comm] using ht
      rw [bundle_apply_of_mem (pointwise_eq_reconCLM hL ht').1 j]; rfl
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hev_open
  set s := ρ / 2
  have hs_pos : 0 < s := half_pos hρ_pos
  have hcd_rect : ∀ t ∈ Icc (-s) s, ∀ x ∈ domK p,
      ContDiffAt ℝ 1 r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) := fun t ht => by
    have hmem : t ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have ht1 : -s ≤ t := ht.1
      have ht2 : t ≤ s := ht.2
      change -(ρ / 2) ≤ t at ht1; change t ≤ ρ / 2 at ht2
      exact ⟨by linarith [hρ_pos], by linarith [hρ_pos]⟩
    simpa [q₀, δq, mul_comm] using hρ_sub hmem
  let Φ : ℝ × ℝ → ℝ := fun ptx =>
    fderiv ℝ r (value p (u + ptx.1 • δu) ptx.2, value p (v + ptx.1 • δv) ptx.2, e + ptx.1 * δe)
      (value p δu ptx.2, value p δv ptx.2, δe) * mode p j ptx.2
  have hΦ_cont : ContinuousOn Φ (Icc (-s) s ×ˢ domK p) := by
    have hv_c : ∀ a b : X, Continuous (fun ptx : ℝ × ℝ => value p (a + ptx.1 • b) ptx.2) :=
      fun a b => by
        have : (fun ptx : ℝ × ℝ => value p (a + ptx.1 • b) ptx.2) =
            fun ptx => value p a ptx.2 + ptx.1 * value p b ptx.2 := by
          funext ⟨t, x⟩; rw [value_add hL, value_smul]
        rw [this]
        exact ((continuous_value hL a).comp continuous_snd).add
          (continuous_fst.mul ((continuous_value hL b).comp continuous_snd))
    have hcurve : Continuous (fun ptx : ℝ × ℝ =>
        (value p (u + ptx.1 • δu) ptx.2, value p (v + ptx.1 • δv) ptx.2, e + ptx.1 * δe)) :=
      (hv_c u δu).prodMk ((hv_c v δv).prodMk (continuous_const.add (continuous_fst.mul continuous_const)))
    have hdir_c : Continuous (fun ptx : ℝ × ℝ => (value p δu ptx.2, value p δv ptx.2, δe)) :=
      ((continuous_value hL δu).comp continuous_snd).prodMk
        (((continuous_value hL δv).comp continuous_snd).prodMk continuous_const)
    intro ptx hptx
    have hfd_c : ContinuousAt (fun z : ℝ × ℝ × ℝ => fderiv ℝ r z)
        (value p (u + ptx.1 • δu) ptx.2, value p (v + ptx.1 • δv) ptx.2, e + ptx.1 * δe) :=
      (hcd_rect ptx.1 hptx.1 ptx.2 hptx.2).continuousAt_fderiv (by simp)
    have h1 := ContinuousAt.comp (f := fun q : ℝ × ℝ =>
        (value p (u + q.1 • δu) q.2, value p (v + q.1 • δv) q.2, e + q.1 * δe))
      hfd_c hcurve.continuousAt
    exact ((h1.clm_apply hdir_c.continuousAt).mul
      ((continuous_mode p j).comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ_cont
  have hderiv_int : HasDerivAt (fun t : ℝ =>
      ∫ x in Ioc (-(p.L / 2)) (p.L / 2),
        r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x)
      (∫ x in Ioc (-(p.L / 2)) (p.L / 2), Φ (0, x)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μK p)
      (F := fun t x => r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x)
      (F' := fun t x => Φ (t, x))
      (bound := fun _ => max M 0)
      (s := Ioo (-s) s)
      (Ioo_mem_nhds (by linarith [hs_pos]) hs_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds (by linarith : -s < 0) hs_pos] with t ht
      exact ((continuousOn_react_curve hL fun x hx =>
        (hcd_rect t (Ioo_subset_Icc_self ht) x hx).continuousAt).mul
        (continuous_mode p j).continuousOn).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc
    · have hi : IntegrableOn (fun x => r (value p u x, value p v x, e) * mode p j x)
          (Ioc (-(p.L / 2)) (p.L / 2)) volume :=
        (((continuousOn_react_curve hL fun x hx => (hr x hx).continuousAt).mul
          (continuous_mode p j).continuousOn).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
      simp only [zero_smul, add_zero, zero_mul]
      exact hi
    · exact (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨neg_nonpos.mpr hs_pos.le, hs_pos.le⟩, hx⟩)).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht =>
        (hM (t, x) ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hx⟩).trans (le_max_left _ _)
    · have : IsFiniteMeasure (μK p) := ⟨by simp [μK]⟩
      exact integrable_const (max M 0)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht => by
        have hfd := (hcd_rect t (Ioo_subset_Icc_self ht) x (Ioc_subset_Icc_self hx)).differentiableAt_one.hasFDerivAt
        have h1 : HasDerivAt (fun τ : ℝ => value p (u + τ • δu) x) (value p δu x) t := by
          have : (fun τ : ℝ => value p (u + τ • δu) x) = fun τ => value p u x + τ * value p δu x := by
            funext τ; rw [value_add hL, value_smul]
          rw [this]; simpa using ((hasDerivAt_id t).mul_const (value p δu x)).const_add (value p u x)
        have h2 : HasDerivAt (fun τ : ℝ => value p (v + τ • δv) x) (value p δv x) t := by
          have : (fun τ : ℝ => value p (v + τ • δv) x) = fun τ => value p v x + τ * value p δv x := by
            funext τ; rw [value_add hL, value_smul]
          rw [this]; simpa using ((hasDerivAt_id t).mul_const (value p δv x)).const_add (value p v x)
        have h3 : HasDerivAt (fun τ : ℝ => e + τ * δe) δe t := by
          simpa using ((hasDerivAt_id t).mul_const δe).const_add e
        exact (hfd.comp_hasDerivAt t (h1.prodMk (h2.prodMk h3))).mul_const (mode p j x)
  have hscaled := (hderiv_int.const_mul (Real.sqrt (q p j))).div_const p.L
  have hfun : (fun t : ℝ => ∫ x in -(p.L / 2)..(p.L / 2),
      r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x) =
      fun t => ∫ x in Ioc (-(p.L / 2)) (p.L / 2),
        r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x :=
    funext fun _ => intervalIntegral.integral_of_le (by linarith)
  have hval : ∫ x in Ioc (-(p.L / 2)) (p.L / 2), Φ (0, x) =
      ∫ x in -(p.L / 2)..(p.L / 2),
        fderiv ℝ r (value p u x, value p v x, e) (value p δu x, value p δv x, δe) * mode p j x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [Φ]
  have hres : HasDerivAt (fun t : ℝ =>
      Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
        r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x) / p.L)
      (analysis p (fun x => fderiv ℝ r (value p u x, value p v x, e)
        (value p δu x, value p δv x, δe)) j) 0 := by
    have hfun_eq : (fun t : ℝ =>
        Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
          r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x) / p.L) =
        fun t : ℝ =>
          Real.sqrt (q p j) * (∫ x in Ioc (-(p.L / 2)) (p.L / 2),
            r (value p (u + t • δu) x, value p (v + t • δv) x, e + t * δe) * mode p j x) / p.L := by
      funext t; rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hfun_eq]; simpa [analysis, hval] using hscaled
  exact hres.congr_of_eventuallyEq hev_mem

theorem fderiv_pointwise_coord {p : Model} (hL : 0 < p.L) {r : Reaction}
    {e δe : ℝ} {u v δu δv : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) (j : ℕ) :
    (fderiv ℝ (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) (e, u, v) (δe, δu, δv)) j =
      analysis p (fun x => fderiv ℝ r (value p u x, value p v x, e)
        (value p δu x, value p δv x, δe)) j := by
  have hdiff := (contDiffAt_pointwise hL hr).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => ((e, u, v) : ℝ × X × X) + t • (δe, δu, δv)) (δe, δu, δv) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((δe, δu, δv) : ℝ × X × X)).const_add (e, u, v)
  have h0 : ((e, u, v) : ℝ × X × X) + (0 : ℝ) • (δe, δu, δv) = (e, u, v) := by simp
  have hfd := (coordCLM j).hasFDerivAt.comp (e, u, v) hdiff.hasFDerivAt
  rw [← h0] at hfd
  have h1 : HasDerivAt (fun t : ℝ =>
      bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv)) j)
      ((fderiv ℝ (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) (e, u, v) (δe, δu, δv)) j) 0 := by
    have hc := hfd.comp_hasDerivAt 0 hline
    have hfun : (fun t : ℝ => bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv)) j) =
        ((coordCLM j) ∘ fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) ∘
          (fun t : ℝ => ((e, u, v) : ℝ × X × X) + t • (δe, δu, δv)) := by
      funext t
      show (bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv))) j =
        (bundle (pointwise p r (e + t * δe) (u + t • δu) (v + t • δv))) j
      rfl
    have hder : ((coordCLM j).comp (fderiv ℝ (fun q : ℝ × X × X =>
        bundle (pointwise p r q.1 q.2.1 q.2.2)) ((e, u, v) + (0 : ℝ) • (δe, δu, δv)))) (δe, δu, δv) =
        (fderiv ℝ (fun q : ℝ × X × X => bundle (pointwise p r q.1 q.2.1 q.2.2)) (e, u, v) (δe, δu, δv)) j := by
      rw [h0]; rfl
    rw [hfun, ← hder]
    exact hc
  exact h1.unique (hasDerivAt_pointwise_coord hL (fun x hx => (hr x hx).of_le (by simp)) j)

private lemma memℓp_analysis_mul_value {p : Model} (hL : 0 < p.L) {r : Reaction} {e : ℝ} {u v y : X}
    (hr : ∀ x ∈ domK p, ContDiffAt ℝ 1 r (value p u x, value p v x, e)) :
    Memℓp (analysis p fun x => r (value p u x, value p v x, e) * value p y x) 2 := by
  have hm := (pointwise_eq_reconCLM hL hr).1
  have hv : ∀ x ∈ domK p, value p (bundle (pointwise p r e u v)) x = r (value p u x, value p v x, e) :=
    value_analysis_eq hL (continuousOn_react_curve hL fun x hx => (hr x hx).continuousAt) hm
  have heq : analysis p (fun x => r (value p u x, value p v x, e) * value p y x) =
      fun j => specMul p (bundle (pointwise p r e u v)) y j := by
    funext i
    rw [← analysis_mul_eq_specMul hL (bundle (pointwise p r e u v)) y i]
    unfold analysis; congr 1; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx; dsimp only; rw [hv x hx]
  rw [heq]
  exact (specMul p (bundle (pointwise p r e u v)) y).property

private theorem fderiv_proj_pointwise_u {p : Model} (hL : 0 < p.L) (n : ℕ) (r : Reaction)
    {e : ℝ} {u v y : X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    fderiv ℝ (fun u' => proj n (bundle (pointwise p r e u' v))) u y =
      proj n (bundle (analysis p fun x => d1 r (value p u x, value p v x, e) * value p y x)) := by
  let Φ : ℝ × X × X → X := fun q => bundle (pointwise p r q.1 q.2.1 q.2.2)
  have hΦ : DifferentiableAt ℝ Φ (e, u, v) := (contDiffAt_pointwise hL hr).differentiableAt (by simp)
  have hinj : HasFDerivAt (fun u' : X => (e, u', v))
      ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))) u :=
    (hasFDerivAt_const e u).prodMk ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))
  have h1 : HasFDerivAt (Φ ∘ fun u' : X => (e, u', v))
      ((fderiv ℝ Φ (e, u, v)).comp ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X)))) u :=
    hΦ.hasFDerivAt.comp u hinj
  have h2 : HasFDerivAt (fun u' : X => projCLM n (Φ (e, u', v)))
      ((projCLM n).comp ((fderiv ℝ Φ (e, u, v)).comp ((0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X))))) u :=
    (projCLM n).hasFDerivAt.comp u h1
  have hfun : (fun u' : X => proj n (bundle (pointwise p r e u' v))) =
      fun u' => projCLM n (Φ (e, u', v)) :=
    funext fun u' => (projCLM_eq_proj n _).symm
  rw [hfun, h2.fderiv]
  ext j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, projCLM_eq_proj, proj_apply]
  have hmem := memℓp_analysis_mul_value hL (y := y) fun x hx =>
    contDiffAt_d1 (k := 1) ((hr x hx).of_le (by simp))
  rw [bundle_apply_of_mem hmem j]
  split_ifs
  · rw [fderiv_pointwise_coord hL hr j]
    unfold analysis; congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only; rw [value_zero]
    have hdec : (value p y x, (0 : ℝ), (0 : ℝ)) = value p y x • ((1, 0, 0) : ℝ × ℝ × ℝ) := by ext <;> simp
    rw [hdec, map_smul, smul_eq_mul]; unfold d1; ring
  · rfl

private theorem fderiv_proj_pointwise_v {p : Model} (hL : 0 < p.L) (n : ℕ) (r : Reaction)
    {e : ℝ} {u v y : X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    fderiv ℝ (fun v' => proj n (bundle (pointwise p r e u v'))) v y =
      proj n (bundle (analysis p fun x => d2 r (value p u x, value p v x, e) * value p y x)) := by
  let Φ : ℝ × X × X → X := fun q => bundle (pointwise p r q.1 q.2.1 q.2.2)
  have hΦ : DifferentiableAt ℝ Φ (e, u, v) := (contDiffAt_pointwise hL hr).differentiableAt (by simp)
  have hinj : HasFDerivAt (fun v' : X => (e, u, v'))
      ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))) v :=
    (hasFDerivAt_const e v).prodMk ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))
  have h1 : HasFDerivAt (Φ ∘ fun v' : X => (e, u, v'))
      ((fderiv ℝ Φ (e, u, v)).comp ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X)))) v :=
    hΦ.hasFDerivAt.comp v hinj
  have h2 : HasFDerivAt (fun v' : X => projCLM n (Φ (e, u, v')))
      ((projCLM n).comp ((fderiv ℝ Φ (e, u, v)).comp ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))))) v :=
    (projCLM n).hasFDerivAt.comp v h1
  have hfun : (fun v' : X => proj n (bundle (pointwise p r e u v'))) =
      fun v' => projCLM n (Φ (e, u, v')) :=
    funext fun v' => (projCLM_eq_proj n _).symm
  rw [hfun, h2.fderiv]
  ext j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, projCLM_eq_proj, proj_apply]
  have hmem := memℓp_analysis_mul_value hL (y := y) fun x hx =>
    contDiffAt_d2 (k := 1) ((hr x hx).of_le (by simp))
  rw [bundle_apply_of_mem hmem j]
  split_ifs
  · rw [fderiv_pointwise_coord hL hr j]
    unfold analysis; congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only; rw [value_zero]
    have hdec : ((0 : ℝ), value p y x, (0 : ℝ)) = value p y x • ((0, 1, 0) : ℝ × ℝ × ℝ) := by ext <;> simp
    rw [hdec, map_smul, smul_eq_mul]; unfold d2; ring
  · rfl

private theorem deriv_proj_pointwise_e {p : Model} (hL : 0 < p.L) (n : ℕ) (r : Reaction)
    {e : ℝ} {u v : X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    deriv (fun e' => proj n (bundle (pointwise p r e' u v))) e =
      proj n (bundle (analysis p fun x => d3 r (value p u x, value p v x, e))) := by
  let Φ : ℝ × X × X → X := fun q => bundle (pointwise p r q.1 q.2.1 q.2.2)
  have hΦ : DifferentiableAt ℝ Φ (e, u, v) := (contDiffAt_pointwise hL hr).differentiableAt (by simp)
  have hinj : HasDerivAt (fun e' : ℝ => (e', u, v)) ((1 : ℝ), (0 : X), (0 : X)) e :=
    (hasDerivAt_id e).prodMk ((hasDerivAt_const e u).prodMk (hasDerivAt_const e v))
  have h1 : HasDerivAt (Φ ∘ fun e' : ℝ => (e', u, v)) (fderiv ℝ Φ (e, u, v) (1, 0, 0)) e :=
    hΦ.hasFDerivAt.comp_hasDerivAt e hinj
  have h2 : HasDerivAt (fun e' : ℝ => projCLM n (Φ (e', u, v)))
      (projCLM n (fderiv ℝ Φ (e, u, v) (1, 0, 0))) e :=
    (projCLM n).hasFDerivAt.comp_hasDerivAt e h1
  have hfun : (fun e' : ℝ => proj n (bundle (pointwise p r e' u v))) =
      fun e' => projCLM n (Φ (e', u, v)) :=
    funext fun e' => (projCLM_eq_proj n _).symm
  rw [hfun, h2.deriv]
  ext j
  rw [projCLM_eq_proj, proj_apply, proj_apply]
  have hmem : Memℓp (analysis p fun x => d3 r (value p u x, value p v x, e)) 2 :=
    (pointwise_eq_reconCLM hL fun x hx =>
      contDiffAt_d3 (k := 1) ((hr x hx).of_le (by simp))).1
  rw [bundle_apply_of_mem hmem j]
  split_ifs
  · rw [fderiv_pointwise_coord hL hr j]
    unfold analysis; congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ => by simp [d3, value_zero]
  · rfl

theorem fderiv_F_u {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun u' => F p n e u' v) u y =
      proj n (bundle (analysis p fun x => d1 p.f (value p u x, value p v x, e) * value p y x)) :=
  fderiv_proj_pointwise_u hL n p.f fun x hx => contDiffAt_f_reaction (hs.1 x hx).1

theorem fderiv_F_v {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun v' => F p n e u v') v y =
      proj n (bundle (analysis p fun x => d2 p.f (value p u x, value p v x, e) * value p y x)) :=
  fderiv_proj_pointwise_v hL n p.f fun x hx => contDiffAt_f_reaction (hs.1 x hx).1

theorem deriv_F_e {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    deriv (fun e' => F p n e' u v) e =
      proj n (bundle (analysis p fun x => d3 p.f (value p u x, value p v x, e))) :=
  deriv_proj_pointwise_e hL n p.f fun x hx => contDiffAt_f_reaction (hs.1 x hx).1

private theorem fderiv_Q_proj_u {p : Model} (hL : 0 < p.L) (n : ℕ) (r : Reaction)
    {e : ℝ} {u v y : X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    fderiv ℝ (fun u' => flat (-1) + proj n (Q (bundle (pointwise p r e u' v)))) u y =
      proj n (Q (bundle (analysis p fun x => d1 r (value p u x, value p v x, e) * value p y x))) := by
  have hQ_comm : ∀ w : X, proj n (Q w) = Q (proj n w) := fun w => by
    ext j; simp only [proj_apply, Q_apply]; split_ifs <;> rfl
  have hrew : (fun u' => flat (-1) + proj n (Q (bundle (pointwise p r e u' v)))) =
      (fun _ : X => flat (-1)) + ⇑QCLM ∘ (fun u' => proj n (bundle (pointwise p r e u' v))) :=
    funext fun u' => by simp only [Pi.add_apply, Function.comp_apply, QCLM_eq_Q, hQ_comm]
  rw [hrew, hQ_comm]
  have hcd := ((contDiffAt_pointwise hL hr).comp u
    ((contDiffAt_const (c := e)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := v)))))
  have hpd : DifferentiableAt ℝ (fun u' => proj n (bundle (pointwise p r e u' v))) u :=
    ((projCLM n).differentiableAt.comp u (hcd.differentiableAt (by simp))).congr_of_eventuallyEq
      (Eventually.of_forall fun u' => (projCLM_eq_proj n _).symm)
  have hf := (hasFDerivAt_const (flat (-1)) u).add (QCLM.hasFDerivAt.comp u hpd.hasFDerivAt)
  rw [hf.fderiv, add_apply, zero_apply, zero_add,
    ContinuousLinearMap.comp_apply, QCLM_eq_Q, fderiv_proj_pointwise_u hL n r hr]

private theorem fderiv_Q_proj_v {p : Model} (hL : 0 < p.L) (n : ℕ) (r : Reaction)
    {e : ℝ} {u v y : X} (hr : ∀ x ∈ domK p, ContDiffAt ℝ ∞ r (value p u x, value p v x, e)) :
    fderiv ℝ (fun v' => flat (-1) + proj n (Q (bundle (pointwise p r e u v')))) v y =
      proj n (Q (bundle (analysis p fun x => d2 r (value p u x, value p v x, e) * value p y x))) := by
  have hQ_comm : ∀ w : X, proj n (Q w) = Q (proj n w) := fun w => by
    ext j; simp only [proj_apply, Q_apply]; split_ifs <;> rfl
  have hrew : (fun v' => flat (-1) + proj n (Q (bundle (pointwise p r e u v')))) =
      (fun _ : X => flat (-1)) + ⇑QCLM ∘ (fun v' => proj n (bundle (pointwise p r e u v'))) :=
    funext fun v' => by simp only [Pi.add_apply, Function.comp_apply, QCLM_eq_Q, hQ_comm]
  rw [hrew, hQ_comm]
  have hcd := ((contDiffAt_pointwise hL hr).comp v
    ((contDiffAt_const (c := e)).prodMk ((contDiffAt_const (c := u)).prodMk contDiffAt_id)))
  have hpd : DifferentiableAt ℝ (fun v' => proj n (bundle (pointwise p r e u v'))) v :=
    ((projCLM n).differentiableAt.comp v (hcd.differentiableAt (by simp))).congr_of_eventuallyEq
      (Eventually.of_forall fun v' => (projCLM_eq_proj n _).symm)
  have hf := (hasFDerivAt_const (flat (-1)) v).add (QCLM.hasFDerivAt.comp v hpd.hasFDerivAt)
  rw [hf.fderiv, add_apply, zero_apply, zero_add,
    ContinuousLinearMap.comp_apply, QCLM_eq_Q, fderiv_proj_pointwise_v hL n r hr]

theorem fderiv_G_u {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun u' => G p n e u' v) u y =
      proj n (Q (bundle (analysis p fun x => d1 p.g (value p u x, value p v x, e) * value p y x))) :=
  fderiv_Q_proj_u hL n p.g fun x hx => (hs.1 x hx).2

theorem fderiv_G_v {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y : X} (hs : safe p e u v) :
    fderiv ℝ (fun v' => G p n e u v') v y =
      proj n (Q (bundle (analysis p fun x => d2 p.g (value p u x, value p v x, e) * value p y x))) :=
  fderiv_Q_proj_v hL n p.g fun x hx => (hs.1 x hx).2

theorem deriv_G_e {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v : X} (hs : safe p e u v) :
    deriv (fun e' => G p n e' u v) e =
      proj n (Q (bundle (analysis p fun x => d3 p.g (value p u x, value p v x, e)))) := by
  have hQ_comm : ∀ w : X, proj n (Q w) = Q (proj n w) := fun w => by
    ext j; simp only [proj_apply, Q_apply]; split_ifs <;> rfl
  have hrew : (fun e' => G p n e' u v) =
      (fun _ : ℝ => flat (-1)) + ⇑QCLM ∘ (fun e' => proj n (bundle (pointwise p p.g e' u v))) :=
    funext fun e' => by unfold G; simp only [Pi.add_apply, Function.comp_apply, QCLM_eq_Q, hQ_comm]
  rw [hrew, hQ_comm]
  have hcd := ((contDiffAt_pointwise hL fun x hx => (hs.1 x hx).2).comp e
    (contDiffAt_id.prodMk ((contDiffAt_const (c := u)).prodMk (contDiffAt_const (c := v)))))
  have hpd : DifferentiableAt ℝ (fun e' => proj n (bundle (pointwise p p.g e' u v))) e :=
    ((projCLM n).differentiableAt.comp e (hcd.differentiableAt (by simp))).congr_of_eventuallyEq
      (Eventually.of_forall fun e' => (projCLM_eq_proj n _).symm)
  have hd := (hasDerivAt_const e (flat (-1))).add (QCLM.hasFDerivAt.comp_hasDerivAt e hpd.hasDerivAt)
  rw [hd.deriv, zero_add, QCLM_eq_Q, deriv_proj_pointwise_e hL n p.g fun x hx => (hs.1 x hx).2]

/-! ### `L²` polarization and self-adjointness of `D_u F` -/

theorem tsum_coef_mul_eq_integral {p : Model} (hL : 0 < p.L) (w y : X) :
    ∑' j : ℕ, coef p w j * coef p y j =
      (∫ x in -(p.L / 2)..(p.L / 2), value p w x * value p y x) / p.L := by
  have hsq_eq : ∀ z : X, ∑' j : ℕ, (coef p z j) ^ 2 =
      (∫ x in -(p.L / 2)..(p.L / 2), (value p z x) ^ 2) / p.L := fun z => by
    have hv : MemLp (value p z) 2 (μK p) := memLp_of_continuousOn_Ioc (continuous_value hL z).continuousOn
    have hc := (cosine_parseval hL hv).2
    rw [← hc]; refine tsum_congr fun j => ?_
    have h := analysis_value_eq hL z j
    unfold analysis at h; unfold coef
    congr 1
    have hq_ne : Real.sqrt (q p j) ≠ 0 := (Real.sqrt_pos_of_pos (q_pos p j)).ne'
    have heq : (∫ x in -(p.L / 2)..(p.L / 2), value p z x * mode p j x) / p.L =
        (Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2), value p z x * mode p j x) / p.L) /
        Real.sqrt (q p j) := by field_simp [hL.ne', hq_ne]
    rw [heq, h]
  have hs_add : Summable fun j : ℕ => (coef p (w + y) j) ^ 2 :=
    (summable_sq (w + y)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]; exact div_le_self (sq_nonneg _) (q_ge_one p j)
  have hs_sub : Summable fun j : ℕ => (coef p (w - y) j) ^ 2 :=
    (summable_sq (w - y)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      unfold coef; rw [div_pow, Real.sq_sqrt (q_pos p j).le]; exact div_le_self (sq_nonneg _) (q_ge_one p j)
  have hL_pol : 4 * ∑' j : ℕ, coef p w j * coef p y j =
      (∑' j : ℕ, (coef p (w + y) j) ^ 2) - ∑' j : ℕ, (coef p (w - y) j) ^ 2 := by
    rw [← hs_add.tsum_sub hs_sub, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have ha : coef p (w + y) j = coef p w j + coef p y j := by
      unfold coef; rw [lp.coeFn_add, Pi.add_apply]; ring
    have hs : coef p (w - y) j = coef p w j - coef p y j := by
      unfold coef; rw [lp.coeFn_sub, Pi.sub_apply]; ring
    rw [ha, hs]; ring
  have hR_pol : 4 * ((∫ x in -(p.L / 2)..(p.L / 2), value p w x * value p y x) / p.L) =
      (∫ x in -(p.L / 2)..(p.L / 2), (value p (w + y) x) ^ 2) / p.L -
      (∫ x in -(p.L / 2)..(p.L / 2), (value p (w - y) x) ^ 2) / p.L := by
    have hi1 : IntervalIntegrable (fun x => (value p (w + y) x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      Continuous.intervalIntegrable ((continuous_value hL (w + y)).pow 2) _ _
    have hi2 : IntervalIntegrable (fun x => (value p (w - y) x) ^ 2) volume (-(p.L / 2)) (p.L / 2) :=
      Continuous.intervalIntegrable ((continuous_value hL (w - y)).pow 2) _ _
    rw [← sub_div, ← intervalIntegral.integral_sub hi1 hi2]
    have hpt : ∀ x, (value p (w + y) x) ^ 2 - (value p (w - y) x) ^ 2 =
        4 * (value p w x * value p y x) := fun x => by
      have hsub : value p (w - y) x = value p w x - value p y x := by
        rw [sub_eq_add_neg, value_add hL, show -y = (-1 : ℝ) • y by simp, value_smul]; ring
      rw [value_add hL, hsub]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
  linarith [hsq_eq (w + y), hsq_eq (w - y)]

theorem fderiv_F_u_selfAdjoint {p : Model} (hL : 0 < p.L) (n : ℕ) {e : ℝ} {u v y₁ y₂ : X}
    (hs : safe p e u v) (h1 : proj n y₁ = y₁) (h2 : proj n y₂ = y₂) :
    ∑' j : ℕ, coef p (fderiv ℝ (fun u' => F p n e u' v) u y₁) j * coef p y₂ j =
      ∑' j : ℕ, coef p y₁ j * coef p (fderiv ℝ (fun u' => F p n e u' v) u y₂) j := by
  have hinner : ∀ a b : X, proj n b = b →
      ∑' j : ℕ, coef p (fderiv ℝ (fun u' => F p n e u' v) u a) j * coef p b j =
      (∫ x in -(p.L / 2)..(p.L / 2),
        d1 p.f (value p u x, value p v x, e) * value p a x * value p b x) / p.L := fun a b hb => by
    rw [fderiv_F_u hL n hs]
    let z : X := bundle (analysis p fun x => d1 p.f (value p u x, value p v x, e) * value p a x)
    have hpj : ∑' j : ℕ, coef p (proj n z) j * coef p b j = ∑' j : ℕ, coef p z j * coef p b j :=
      tsum_congr fun j => by
        by_cases h : n = 0 ∨ j < n
        · simp [coef, proj_apply, h]
        · have hb0 : b j = 0 := by rw [← hb, proj_apply, ite_eq_right h]
          simp [coef, hb0]
    rw [hpj, tsum_coef_mul_eq_integral hL z b]
    have hmem := memℓp_analysis_mul_value hL (y := a) fun x hx =>
      contDiffAt_d1 (k := 1) ((contDiffAt_f_reaction (hs.1 x hx).1).of_le (by simp))
    have hcont : ContinuousOn (fun x => d1 p.f (value p u x, value p v x, e) * value p a x) (domK p) :=
      (continuousOn_react_curve hL fun x hx =>
        (contDiffAt_d1 (k := 0) ((contDiffAt_f_reaction (hs.1 x hx).1).of_le (by simp))).continuousAt).mul
        (continuous_value hL a).continuousOn
    have hvz := value_analysis_eq hL hcont hmem
    congr 1; refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx; rw [hvz x hx]
  have hcomm : ∑' j : ℕ, coef p y₁ j * coef p (fderiv ℝ (fun u' => F p n e u' v) u y₂) j =
      ∑' j : ℕ, coef p (fderiv ℝ (fun u' => F p n e u' v) u y₂) j * coef p y₁ j :=
    tsum_congr fun _ => mul_comm _ _
  rw [hinner y₁ y₂ h2, hcomm, hinner y₂ y₁ h1]
  congr 1; refine intervalIntegral.integral_congr fun _ _ => by ring

end FoldExit.Spectral
