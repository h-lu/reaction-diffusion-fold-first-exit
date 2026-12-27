module

public import Solution.ReducedError.LocalMinimum

public section

/-! # Time Lipschitz estimates at any spatial index after smoothing -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma sob_laplacian_bound (hw : Sob p (j+2) w A) (ht : 0 ≤ t)
    (hy : ∀ i : ℕ, |y i| ≤ t * q p i * |w i|) : Sob p j y (t*A) := by
  refine ⟨mul_nonneg ht hw.nn,fun N => ?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.finite N) (sq_nonneg t))
  unfold weights
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (q_pos _ _).le j)).trans_eq ?_
  rw [pow_add]
  ring

lemma lap_estimate (hw : Sob p (j+2) w A) (hy : lap p w y) : Sob p j y A := by
  have h : Sob p j y (1*A) := by
    apply sob_laplacian_bound hw zero_le_one
    intro i
    rw [hy i,abs_mul,abs_neg,abs_of_nonneg (mu_nonneg _ _),one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  rwa [one_mul] at h

lemma sob_heat_elapsed (hw : Sob p (j+2) w A) (ht : 0 ≤ t) :
    Sob p j (heat p t w - w) (t*A) := by
  apply sob_laplacian_bound hw ht
  intro i
  rw [lp.coeFn_sub,Pi.sub_apply,heat_apply _ _ ht,← sub_one_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hx : -μ p i*t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mu_nonneg _ _)) ht
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)),q]
  linarith only [Real.add_one_le_exp (-μ p i*t),ht]

lemma mild_elapsed (hu : mild p n d s (Icc s t) w f u) (hd : 0 ≤ d) (ht : s ≤ t)
    (hw : Sob p (j+2) w A) (hf : ∀ x ∈ Icc s t, Sob p j (f x) M) :
    Sob p j (u t-w) ((d*A+M)*(t-s)) := by
  have hts := sub_nonneg.mpr ht
  have he := mul_nonneg hd hts
  apply of_lift
  intro N
  let H := lift p N j
  have h := ((lifted_mild hd hu N j).2.2 t (right_mem_Icc.mpr ht)).2.2
  dsimp only at h
  rw [map_sub,h,add_sub_right_comm,← lift_heat _ _ _ he,← map_sub]
  have hi : ‖∫ x in s..t, heat p (d*(t-x)) (H (f x))‖ ≤ ∫ _ in s..t, M := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall ?_)
      intervalIntegrable_const
    intro x hx
    exact (norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hx.2)) _).trans
      (lift_bound (hf x ⟨hx.1.le,hx.2⟩) N)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact (norm_add_le _ _).trans ((add_le_add
    (lift_bound (sob_heat_elapsed hw he) N) hi).trans_eq (by ring))

lemma reduced_elapsed (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (hs : smoothBounds p B m E k) (hθ : θ ∈ Ioc 0 (B.b/2)) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B,
      let z := contact p n m x
      ∀ t ∈ Icc θ z.T, Sob p j (z.v-z.path t) (K*(z.T-t)) := by
  have ht : θ ∈ Ioc (0:ℝ) 1 :=
    ⟨hθ.1,by linarith only [hθ.2,H.hb.2,ip.rp.hb_max_one]⟩
  obtain ⟨A,hA,hb⟩ := reduced_regularity H hs ht hθ.2 (j+2)
  obtain ⟨L,hl,hg⟩ := hR.source j
  refine ⟨1*A+L*(1+A),by positivity,?_⟩
  intro n x hx z t htx
  have hy := input_red H n hx
  have ht₀ := hθ.1.le.trans htx.1
  refine mild_elapsed (mild_restrict_right zero_le_one ht₀ htx.2 hy.red.2.1) zero_le_one htx.2
    (hb n x hx t ⟨ht₀,htx.2⟩ htx.1).slow ?_
  intro u hu
  have h₁ : u ∈ Icc 0 z.T := ⟨ht₀.trans hu.1,hu.2⟩
  have he := red_equilibrium hy h₁
  exact (hg n (e:=0) (by rw [abs_zero]; exact hR.pos.le) he.fast.le he.slow.le
    ((hb n x hx u h₁ (htx.1.trans hu.1)).drop (by omega))).slow

end FoldExit.ReducedError
