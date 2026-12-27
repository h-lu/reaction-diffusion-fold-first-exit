module

public import Solution.Separation.OpenTests

@[expose] public section

/-! # Relating the two omitted pair energies to the resolution scale -/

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

def mass (p : Model) (H n : ℕ) (α : ℝ) := (height p H n α)^2 / μ p n

def unitChange (p : Model) (fast : Bool) (d H n : ℕ) (α ε : ℝ) :=
  if fast then ε*mass p H n α else mass p H n α / μ p n^d

def factor (p : Model) (fast : Bool) (d n : ℕ) (ε : ℝ) :=
  if fast then ε/q p n^(p.h+1) else rate p n d

lemma mass_formula (p : Model) (H n : ℕ) (α : ℝ) :
    mass p H n α = α^2 / q p n^H / μ p n := by
  rw [mass,height,div_pow,Real.sq_sqrt (pow_nonneg (q_pos p n).le _)]

lemma mass_pos (hl : 0 < p.L) (hn : 0 < n) (ha : 0 < α) (H : ℕ) :
    0 < mass p H n α := by
  rw [mass_formula]
  exact div_pos (div_pos (sq_pos_of_pos ha) (pow_pos (q_pos _ _) _)) (mu_pos hl hn)

lemma change_pos (hl : 0 < p.L) (hn : 0 < n) (ha : 0 < α) (he : 0 < ε) :
    0 < unitChange p fast d H n α ε := by
  have hm := mass_pos hl hn ha H
  have hμ := mu_pos hl hn
  unfold unitChange
  split <;> positivity

lemma mass_floor (hl : 0 < p.L) (hn : 0 < n) (H : ℕ) (α : ℝ) :
    α^2/q p n^(H+1) ≤ mass p H n α := by
  have := q_pos p n
  rw [mass_formula,pow_succ (q p n) H,← div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mu_pos hl hn)
    (le_add_of_nonneg_left zero_le_one)

lemma change_floor (hl : 0 < p.L) (hn : 0 < n) (he : 0 < ε) :
    α^2*factor p fast d n ε ≤ unitChange p fast d p.h n α ε := by
  have hm := mass_floor hl hn p.h α
  have hμ := mu_pos hl hn
  have hp := q_pos p n
  cases fast
  · simp only [unitChange,factor,Bool.false_eq_true,ite_false,rate]
    rw [show p.h+d+1=p.h+1+d by omega,pow_add _ (p.h+1) d,mul_one_div,← div_div]
    exact div_le_div₀ (by rw [mass_formula]; positivity) hm (pow_pos hμ _)
      (pow_le_pow_left₀ hμ.le (show μ p n ≤ q p n from le_add_of_nonneg_left zero_le_one) d)
  simp only [unitChange,factor,ite_true]
  rw [← mul_div_assoc,mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hm he.le

lemma rate_ratio (p : Model) (d n : ℕ) (e : ℝ) :
    e/q p n^(p.h+1) = (e*q p n^d)*rate p n d := by
  have := q_pos p n
  rw [rate,show p.h+d+1=p.h+1+d by omega,pow_add _ (p.h+1) d]
  field_simp

lemma slow_cover (hu : ε*q p n^d ≤ 1) :
    resolution p n d ε ≤ 2*factor p false d n ε := by
  rw [resolution,rate_ratio p d]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (rate_pos _ _ _).le hu)).trans_eq
    (two_mul _).symm

lemma fast_cover (hc : 0 < c) (hu : c ≤ ε*q p n^d) :
    resolution p n d ε ≤ (c⁻¹+1)*factor p true d n ε := by
  simp only [resolution,factor,ite_true,rate_ratio p d n ε,add_mul,one_mul]
  exact add_le_add (by rw [le_inv_mul_iff₀ hc]; exact mul_le_mul_of_nonneg_right hu (rate_pos _ _ _).le) le_rfl

end FoldExit.Separation
