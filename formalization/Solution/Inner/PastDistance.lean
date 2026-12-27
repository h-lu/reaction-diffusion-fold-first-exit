module

public import Solution.Inner.LapComparison

@[expose] public section

/-! # Slow path displacement one inner length before the observation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

lemma path_lip (h : Entry S J q₀ n e x z r) (u : UniformPath ip B.b M)
    (hs : θ ∈ Icc (B.b/4) z.T) (ht : t ∈ Icc (B.b/4) z.T) :
    ‖z.path θ - z.path t‖ ≤ M * |θ-t| := by
  have aux (x y : ℝ) (hx : B.b/4 ≤ x) (hy : y ≤ z.T) (hxy : x ≤ y) :
      ‖z.path y-z.path x‖ ≤ M * (y-x) := by
    refine left_estimate hxy u.pos.le (h.red.red.2.1.2.1.mono
      (Icc_subset_Icc (by linarith only [h.hb.1,hx]) hy)) ?_
    intro r hr
    obtain ⟨V,_,_,hd,hv⟩ := ((u.near h.red).2 r ⟨hx.trans hr.1.le,hr.2.le.trans hy⟩).2
    exact ⟨V,hd,hv⟩
  rcases le_total t θ with h₁|h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact aux t θ ht.1 hs.2 h₁
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁),norm_sub_rev]
  exact aux θ t hs.1 ht.2 h₁

lemma past_cost {a : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (ha : d^2 ≤ a) (ha' : a ≤ 1) (he : d^3 = e) (hK : 0 ≤ K) :
    K*e*logWeight a ≤ 2*K*(d*Real.sqrt d) := by
  have h₁ := sqrt_log_bound (sq_pos_of_pos hd) (ha.trans ha')
  rw [Real.sqrt_sq hd.le] at h₁
  have h₂ : d*logWeight a ≤ 2 := (mul_le_mul_of_nonneg_left
    (logWeight_mono (sq_pos_of_pos hd) ha ha') hd.le).trans h₁
  have h₃ : d ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by nlinarith only [hd,hd'])
  rw [← he,show K*d^3*logWeight a = K*d*d*(d*logWeight a) by ring]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K*d*d)).trans
    (by linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ K*d)])

def pastFactor {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ) :=
  2*trackBound S (lagConstants ip D J S.hI.le S.hY.le) ρ + M

lemma past_distance (h : Entry S J q₀ n e x z r) (u : UniformPath ip B.b M)
    (hd : 0 < d) (hd' : d ≤ 1/4) (he : d = η e) (hb : d ≤ B.b/4)
    (hs : trackingCut S J B.ρ * d^2 ≤ d/2) (hw : |θ-z.T| ≤ d*Real.sqrt d) :
    ‖r.v ((θ-d)/e)-z.path (z.T-d)‖ ≤ pastFactor S J B.ρ M*(d*Real.sqrt d) := by
  have h₁ : Real.sqrt d ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hd']⟩
  have h₂ := abs_le.mp (hw.trans ((mul_le_mul_of_nonneg_left h₁ hd.le).trans_eq
    (by ring : d*(1/2) = d/2)))
  have h₃ : B.b/4 ≤ θ-d := by linarith only [h.red.lo,h₂.1,hb,h.hb.1]
  have h₄ : 0 ≤ θ-d := by linarith only [h₃,h.hb.1]
  have h₅ : θ-d ≤ z.T-trackingCut S J B.ρ*η e^2 := by
    rw [← he]
    linarith only [h₂.2,hs]
  let C := lagConstants ip D J S.hI.le S.hY.le
  have h₆ := (h.tracking C le_rfl (θ := θ-d) ⟨h₄,h₅⟩).2.2.2.2
  have h₇ := past_cost hd (by linarith only [hd']) (a := z.T-(θ-d))
    (by nlinarith only [hd,hd',h₂.2]) ((sub_le_self _ h₄).trans h.time)
    (by rw [he,eta_cube h.he.1] : d^3=e) (trackBound_pos S C B.ρ).le
  have h₈ := path_lip h u (θ := θ-d) (t := z.T-d)
    ⟨h₃,by linarith only [hd,h₂.2]⟩ ⟨by linarith only [hb,h.red.lo,h.hb.1],sub_le_self _ hd.le⟩
  rw [sub_sub_sub_cancel_right] at h₈
  rw [pastFactor,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z.path (θ-d)) _).trans (add_le_add
    (h₆.trans h₇) (h₈.trans (mul_le_mul_of_nonneg_left hw u.pos.le)))

end FoldExit.Inner
