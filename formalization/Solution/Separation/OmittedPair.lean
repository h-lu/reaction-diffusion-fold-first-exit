module

public import Solution.Upper.SharpTransfer

@[expose] public section

/-! # Equal physical amplitudes in two omitted cosine modes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Separation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}

def height (p : Model) (H n : ℕ) (α : ℝ) := α / Real.sqrt (q p n ^ H)

def wave (p : Model) (H n j : ℕ) (α : ℝ) : X :=
  lp.single 2 n (height p H n α / tail p n 0) +
  lp.single 2 (n+j) (height p H n α / tail p (n+j) 0)

def addPair (p : Model) (fast : Bool) (H n j : ℕ) (α : ℝ) (x : Input) : Input :=
  if fast then (x.1+wave p H n j α,x.2) else (x.1,x.2+wave p H n j α)

lemma low_zero (hn : k < n) : wave p H n j α k = 0 := by
  have hkj : k ≠ n+j := by omega
  simp [wave,Pi.single_eq_of_ne hn.ne,Pi.single_eq_of_ne hkj]

lemma projected_wave (hh : 1 ≤ p.h) (hn : 0 < n) (u : X) :
    proj n (down p (u+wave p H n j α)) = proj n (down p u) := by
  ext k
  by_cases hk : k < n
  · simp [proj_apply,hk,down_mode hh,low_zero hk]
  simp [proj_apply,hn.ne',hk]

lemma pair_data (hh : 1 ≤ p.h) (hn : 0 < n) :
    data p n (addPair p fast H n j α x) = data p n x := by
  cases fast <;> simp [data,addPair,projected_wave hh hn]

lemma pair_mean (hn : 0 < n) :
    avg (addPair p fast H n j α x).2 = avg x.2 := by
  cases fast <;> simp [addPair,avg,low_zero hn]

lemma reciprocal (p : Model) (n : ℕ) : (tail p n 0)⁻¹ = Real.sqrt (q p n ^ p.h) := by
  have hp := q_pos p n
  rw [tail,Nat.cast_zero,zero_sub,neg_div,Real.rpow_neg hp.le,inv_inv,
    Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp.le]
  congr 1
  ring

lemma pair_coeff (hh : 1 ≤ p.h) (k : ℕ) :
    coef p (down p (wave p H n j α)) k =
      (if k=n then height p H n α else 0)+(if k=n+j then height p H n α else 0) := by
  rw [down_coef hh,wave,lp.coeFn_add,Pi.add_apply,mul_add]
  have he (l : ℕ) : tail p k 0 * (lp.single 2 l (height p H n α / tail p l 0) : X) k =
      if k=l then height p H n α else 0 := by
    by_cases hk : k=l
    · subst k
      rw [lp.single_apply_self,mul_div_cancel₀ _ (tail_pos _ _ _).ne',ite_eq_left rfl]
    simp [hk]
  rw [he,he]

lemma wave_bound (hp : p.h ≤ H) (hj : j ≤ n) (ha : 0 ≤ α) :
    ‖wave p H n j α‖ ≤ 2*Real.sqrt (4^p.h)*α := by
  have hn := q_pos p n
  have he (k : ℕ) (hk : k ≤ n+j) :
      ‖(lp.single 2 k (height p H n α / tail p k 0) : X)‖ ≤ Real.sqrt (4^p.h)*α := by
    rw [lp.norm_single (by norm_num),Real.norm_eq_abs,div_eq_mul_inv,reciprocal,
      height,abs_of_nonneg (by positivity)]
    have hq : q p k ≤ 4*q p n := (q_mono p hk).trans
      ((q_add_le p n j).trans (by linarith only [q_mono p hj]))
    have hu := (pow_le_pow_left₀ (q_pos p k).le hq p.h).trans
      ((mul_pow (4:ℝ) (q p n) p.h).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (q_ge_one p n) hp) (by positivity)))
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity :
      0 ≤ α / Real.sqrt (q p n ^ H))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    field_simp
  exact (norm_add_le _ _).trans ((add_le_add (he n (by omega)) (he _ le_rfl)).trans_eq (by ring))

end FoldExit.Separation
