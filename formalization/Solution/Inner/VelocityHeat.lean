module

public import Solution.Inner.SlowTransport
public import Solution.Incoming.ContactData

public section

/-! # Heat regularity of the reduced velocity at the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {s t a b x D B M : ℝ} {v V w q : X}
    {f g u P : ℝ → X} {c h : ℝ → ℝ}

lemma heat_dist (p : Model) (ha : 0 ≤ a) (v w : X) :
    ‖heat p a v-heat p a w‖ ≤ ‖v-w‖ := by
  rw [← heatCLM_eq_heat p a ha,← heatCLM_eq_heat p a ha,← map_sub,heatCLM_eq_heat]
  exact norm_heat_le p ha _

lemma heat_near (ha : 0 ≤ a) (hv : ‖v-w‖ ≤ M) (hw : ‖heat p a w-w‖ ≤ M) :
    ‖heat p a v-v‖ ≤ 3*M := by
  have hh := (heat_dist p ha v w).trans hv
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub (heat p a v) (heat p a w) w).trans
    (add_le_add hh hw)
  rw [norm_sub_rev] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ((add_le_add h₁ hv).trans_eq (by ring))

lemma terminal_heat {V : ℝ → X} {Q : ℝ} (h : VelocityArc p V q s t B M)
    (hb : 0 < b) (hb' : 2*b ≤ t-s) (ht : t-s ≤ 1) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hq : ‖q‖ ≤ Q) (ha : a ∈ Icc (0:ℝ) (t-s)) :
    ‖heat p a (V t)-V t‖ ≤ 3*(arcCost b B M Q+(M+B))*a^(3/4:ℝ) := by
  rcases ha.1.eq_or_lt with he|hp
  · simp [← he,heat_zero,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
  have hd : a ∈ Ioc (0:ℝ) (t-s) := ⟨hp,ha.2⟩
  have hv := h.terminal hb hb' ht hM hB hq hd
  rw [norm_sub_rev] at hv
  rw [mul_assoc]
  refine heat_near hp.le hv ?_
  exact (h.heat_modulus hb hb' ht hM hq hd).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hM hB)) (by positivity))

section
variable {ip : IncomingParams p} {D : LagBall ip} {Z : Box} {S : StripData ip D Z.b}
    {J : LagRates} {q₀ e : ℝ} {x : Input} {z : Contact} {r : Run}

lemma field_heat (h : Entry S J q₀ n e x z r) (A : OperatorWindow ip)
    (u : UniformPath ip Z.b M) (hc : chartOK p n (buildChart ip.rp.fc n) Z)
    (ha : a ∈ Icc (0:ℝ) (Z.b/2)) :
    ‖heat p a z.V-z.V‖ ≤ 3*reducedCost A J Z.b M * a^(3/4:ℝ) := by
  obtain ⟨V,he,_,hv⟩ := u.velocity_arc h.red h.tube hc A h.hb.1 h.time
  have hp : 0 < Z.b/4 := by linarith only [h.hb.1]
  rw [← he]
  exact terminal_heat hv hp (by linarith only [h.red.lo]) ((sub_le_self _ hp.le).trans h.time)
    (u.pos.le.trans (le_max_left _ _)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (u.amplitude h.red h.tube hc A h.hb.1).1 ⟨ha.1,by linarith only [h.red.lo,ha.2]⟩

lemma psi_heat (h : Entry S J q₀ n e x z r) (A : OperatorWindow ip)
    (u : UniformPath ip Z.b M) (hc : chartOK p n (buildChart ip.rp.fc n) Z)
    (ha : 0 ≤ a) :
    let y := psi p n (buildChart ip.rp.fc n) z
    ‖heat p a y-y‖ ≤ Real.sqrt a * psiSize A M :=
  (norm_heat_sub_self_of_X2 (h.red.psi_summable hc) ha).trans
    (mul_le_mul_of_nonneg_left (h.red.psi_bound hc A (u.terminal h.red h.hb.1)) (Real.sqrt_nonneg _))

end

end FoldExit.Inner
