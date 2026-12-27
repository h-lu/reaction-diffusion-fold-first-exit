module

public import Solution.Observation.Before

@[expose] public section

/-! # A uniform physical-time separation estimate for each run -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
    {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
    {R σ L U N : ℝ} {g : Chart} {m : Family} {E : ℝ}

lemma growth_mono {f : ℝ → ℝ} (h : Growth f b s t) : MonotoneOn f (Icc s t) := by
  intro u hu v hv huv
  have hc : ContinuousOn f (Icc u v) := fun y hy =>
    (h.regular _ ⟨hu.1.trans hy.1,hy.2.trans hv.2⟩).continuousAt.continuousWithinAt
  have he : (fun _ : ℝ => (0:ℝ)) v - 0 ≤ f v-f u := by
    refine scalar_majorant huv continuousOn_const hc ?_
    intro y hy
    have hi : y ∈ Icc s t := ⟨hu.1.trans hy.1.le,hy.2.le.trans hv.2⟩
    exact ⟨_,_,hasDerivAt_const y (0:ℝ),(h.regular _ hi).hasDerivAt,
      (by positivity : 0 ≤ f y^2/16).trans (h.lower _ hi (h.above hi).le)⟩
  exact sub_nonneg.mp (by simpa only [sub_zero] using he)

lemma growth_rise {f : ℝ → ℝ} (h : Growth f b s t) (hu : θ ∈ Icc s t)
    (hd : d ≤ f θ) (hp : 0 ≤ d) : d^2/16*(t-θ) ≤ f t-f θ := by
  have hc : ContinuousOn f (Icc θ t) := fun y hy =>
    (h.regular _ ⟨hu.1.trans hy.1,hy.2⟩).continuousAt.continuousWithinAt
  rw [mul_sub]
  refine scalar_majorant (c:=fun y => d^2/16*y) hu.2 (by fun_prop) hc ?_
  intro y hy
  have hi : y ∈ Icc s t := ⟨hu.1.trans hy.1.le,hy.2.le⟩
  have hm := hd.trans (growth_mono h hu hi hy.1.le)
  refine ⟨_,_,((hasDerivAt_id' y).const_mul (d^2/16)),(h.regular _ hi).hasDerivAt,?_⟩
  rw [mul_one]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hm 2) (by norm_num)).trans
    (h.lower _ hi (h.above hi).le)

def rise (ρ : ℝ) := min (ρ/4) (ρ^2/64)

lemma rise_pos (hp : 0 < a) : 0 < rise a := by unfold rise; positivity

def separates (ρ : ℝ) (r : Run) : Prop :=
  ∀ t ∈ Icc 0 r.t, rise ρ * min 1 (r.t-t) ≤ ρ - avg (r.u t)

theorem separates_of_flight (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ha : a^15 ≤ B.ρ/2) : separates B.ρ r := by
  intro t ht
  by_cases hg : avg (r.u t) ≤ 3*B.ρ/4
  · exact (mul_le_of_le_one_right (rise_pos h.hρ).le (min_le_left _ _)).trans
      ((min_le_left _ _).trans (by linarith only [hg]))
  have hl : cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a ≤ t :=
    le_of_not_ge fun ht' => hg (prior_mean h ha ⟨ht.1,ht'⟩)
  have h₁ := growth_rise (h.growth h.terminal h.reached.le) ⟨hl,ht.2⟩
    (show B.ρ/2 ≤ offset (buildChart ip.rp.fc n) z r t by
      rw [offset]
      linarith only [hg,(abs_le.mp h.location).2]) (half_pos h.hρ).le
  rw [offset,offset,h.hit,sub_sub_sub_cancel_right,show (B.ρ/2)^2/16=B.ρ^2/64 by ring] at h₁
  exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min zero_le_one (sub_nonneg.mpr ht.2)) (by positivity)).trans h₁

end FoldExit.Observation
