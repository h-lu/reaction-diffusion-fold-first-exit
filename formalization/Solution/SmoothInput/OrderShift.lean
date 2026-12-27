module

public import Solution.SmoothInput.LiftingPolynomials

@[expose] public section

/-! # A change of Sobolev order for the two omitted modes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}

def higher (p : Model) (k : ℕ) := {p with h := p.h+k}

lemma raised_coordinate (p : Model) (k i j : ℕ) (s : ℝ) :
    Real.sqrt (q p i ^ k) * (lp.single 2 j (s/tail p j 0) : X) i =
    (lp.single 2 j (s/tail (higher p k) j 0) : X) i := by
  by_cases hi : i = j
  · subst i
    rw [lp.single_apply_self,lp.single_apply_self,div_eq_mul_inv,reciprocal,div_eq_mul_inv,
      reciprocal]
    change _ = s * Real.sqrt (q p j ^ (p.h+k))
    rw [pow_add,Real.sqrt_mul (pow_nonneg (q_pos _ _).le _)]
    ring
  simp [hi]

lemma lift_wave (p : Model) (k H n j : ℕ) (α : ℝ) :
    lift p (wave p H n j α) k = wave (higher p k) H n j α := by
  ext i
  rw [lift_apply (smooth_wave p H n j α),wave,wave,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_add,Pi.add_apply,mul_add,raised_coordinate,raised_coordinate]
  rfl

lemma wave_step (p : Model) (H n j : ℕ) (α : ℝ) :
    wave p (H+1) n j α = wave p H n j (α/Real.sqrt (q p n)) := by
  have he : height p (H+1) n α = height p H n (α/Real.sqrt (q p n)) := by
    rw [height,height,pow_succ',Real.sqrt_mul (q_pos _ _).le,div_eq_mul_inv, mul_inv]
    simp only [div_eq_mul_inv,mul_assoc]
  rw [wave,wave,he]

lemma wave_small (hl : 0 < p.L) (hH : p.h < H) (ha : 0 ≤ α) (j : ℕ) :
    Tendsto (fun n => wave p H n j α) atTop (𝓝 0) := by
  obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : H ≠ 0)
  have hq : Tendsto (q p) atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  have ht := (Real.tendsto_sqrt_atTop.comp hq).const_div_atTop α
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb := ht.const_mul (2*Real.sqrt (4^p.h))
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [wave_step]
  exact wave_bound (Nat.le_of_lt_succ hH) hn (div_nonneg ha (Real.sqrt_nonneg _))

lemma boost_near (hl : 0 < p.L) (ha : 0 ≤ α) {P : Set Tower} (hp : P ∈ 𝓝 z) :
    ∀ᶠ H in atTop, ∀ᶠ n in atTop, boost p z H n α ∈ P := by
  let L := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have ht : Tendsto (fun i : ℕ × ℕ => boost p z i.1 i.2 α) L (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have hw : Tendsto (fun i : ℕ × ℕ => lift p (wave p i.1 i.2 1 α) k) L (𝓝 0) := by
      intro S hs
      change ∀ᶠ H in atTop, ∀ᶠ n in atTop, lift p (wave p H n 1 α) k ∈ S
      filter_upwards [eventually_gt_atTop (higher p k).h] with H hH
      simp only [lift_wave]
      exact wave_small (p:=higher p k) hl hH ha 1 hs
    simpa only [add_zero,boost,Pi.add_apply] using hw.const_add (z k)
  exact ht hp

end FoldExit.SmoothInput
