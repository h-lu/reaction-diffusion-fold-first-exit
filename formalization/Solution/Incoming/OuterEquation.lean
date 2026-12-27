module

public import Solution.Incoming.OuterDefect

@[expose] public section

/-! # The outer comparison in slow time -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}
    {I : X} {P : ℝ → X} {θ : ℝ}

def normalized (r : Run) (z : Contact) (e t : ℝ) := e⁻¹ • (r.v (t/e)-z.path t)

def normalizedSource (ip : IncomingParams p) (n : ℕ) (r : Run) (z : Contact) (e t : ℝ) :=
  e⁻¹ • (G p n e (r.u (t/e)) (r.v (t/e)) - slow p n (buildChart ip.rp.fc n) (z.path t))

lemma Entry.normalized_mild (h : Entry S J q₀ n e x z r) (ht : t ≤ z.T) (ht' : t/e ≤ r.t) :
    mild p n 1 0 (Icc 0 t) 0 (normalizedSource ip n r z e) (normalized r z e) := by
  exact slow_difference (u := r.v) (v := z.path) (T := t) (n := n) (p := p)
    (f := fun y => G p n e (r.u y) (r.v y))
    (g := fun y => slow p n (buildChart ip.rp.fc n) (z.path y))
    h.he.1 (h.stopped.mild ht').2 (mild_mono h.red.red.2.1 (Icc_subset_Icc_right ht))

lemma Entry.height (h : Entry S J q₀ n e x z r) (ht : θ ∈ Ico 0 z.T) :
    (z.T-θ)/2/4 ≤ (buildChart ip.rp.fc n).height (z.path θ) := by
  by_cases hh : B.b/4 ≤ θ
  · linarith only [(h.tube.path θ ⟨hh,ht.2⟩).2.2.2,ht.2]
  have hx : θ ≤ B.b/2 := by linarith only [h.hb.1,hh]
  linarith only [(h.red.strip θ ⟨ht.1,hx⟩).2.1,h.hb.1,h.red.hi,ht.1]

lemma Entry.linear_estimate (h : Entry S J q₀ n e x z r)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (ht : θ ∈ Ico 0 z.T) {Y : X} (hp : proj n Y = Y) :
    ‖fderiv ℝ (slow p n (buildChart ip.rp.fc n)) (z.path θ) Y‖ ≤
      (2*A.linear) * (Real.sqrt (z.T-θ))⁻¹ * ‖Y‖ := by
  have hr := sub_pos.mpr ht.2
  have hr' := (sub_le_self _ ht.1).trans h.time
  have ht' := Ico_subset_Icc_self ht
  have hf := h.red.field θ ht'
  have hb := slow_derivative_sqrt (D := D) hc hf.lower (h.red.path θ ht').1
    ((h.red.path θ ht').2.trans (half_lt_self D.hR)) (half_pos hr)
    ((half_lt_self hr).le.trans hr') (h.height ht) hp (hf.bounds A).joint
  have hs : Real.sqrt (z.T-θ) ≤ 2 * Real.sqrt ((z.T-θ)/2) := by
    rw [Real.sqrt_div hr.le]
    have ha : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm 2]
    exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
  change ‖_‖ ≤ A.linear * ‖Y‖ / _ at hb
  refine hb.trans ?_
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg A.linear_pos.le (norm_nonneg Y))]

def slowDefect (ip : IncomingParams p) (n : ℕ) (r : Run) (z : Contact) (e t : ℝ) :=
  let L := fderiv ℝ (slow p n (buildChart ip.rp.fc n)) (z.path t)
  normalizedSource ip n r z e t - (L (normalized r z e t) + incomingK ip.rp.fc n (z.path t))

lemma Entry.compare (h : Entry S J q₀ n e x z r)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < z.T) (ht' : t/e ≤ r.t)
    (hN : 0 ≤ N) (hb : ∀ y ∈ Icc s t, spatial p 0 (slowDefect ip n r z e y) ≤ N) :
    ‖normalized r z e t-P t‖ ≤ Real.exp (2*(2*A.linear)) * (‖normalized r z e s-P s‖ + 4*N) := by
  have ht0 : Icc 0 t ⊆ Ico 0 z.T := fun _ hy => ⟨hy.1,hy.2.trans_lt ht⟩
  have hu := mild_sub (h.normalized_mild ht.le ht') (mild_mono hm ht0)
  have hv := mild_restrict_right zero_le_one hs hst hu
  refine heat_gronwall (u := fun y => normalized r z e y-P y)
    (f := fun y => normalizedSource ip n r z e y - variationSource ip n z P y)
    (p := p) (n := n) (L := 2*A.linear) hst ht ((sub_le_self _ hs).trans h.time)
    (mul_nonneg (by norm_num) A.linear_pos.le) hN hv ?_
  intro y hy
  have hp := (hv.2.2 y hy).1
  refine ⟨_,h.linear_estimate (Y := normalized r z e y-P y) hc A (ht0 ⟨hs.trans hy.1,hy.2⟩) hp,?_⟩
  dsimp only [variationSource]
  rw [map_sub,show ∀ a b c d : X, a-(b+c)-(d-b) = a-(d+c) by intros; abel]
  exact hb y hy

end FoldExit.Incoming
