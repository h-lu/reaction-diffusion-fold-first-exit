module

public import Solution.Correction.VariationSteps

@[expose] public section

/-! # Starting the two first variations at equal remaining time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}
variable {P' : ℝ → X}

lemma Slice.elapsed (ha : Slice H a) :
    ∃ L > (0:ℝ), ∀ {n x Z P w}, Variation H n x Z P w →
      ∀ t ∈ Icc a H.d, ‖P t-P a‖ ≤ L*(t-a) := by
  obtain ⟨A,hA,hv⟩ := ha.variation (0+2)
  obtain ⟨C,hC,hf⟩ := ha.drive 0
  refine ⟨1*A+C,by positivity,?_⟩
  intro n x Z P w r t ht
  have hm := mild_mono r.equation (Icc_subset_Icc_right ht.2)
  exact (mild_elapsed (mild_restrict_right zero_le_one ha.pos.le ht.1 hm)
    zero_le_one ht.1 (hv r a ⟨ha.pos.le,ha.stop⟩ le_rfl)
    (fun s hs => hf r s ⟨ha.pos.le.trans hs.1,hs.2.trans ht.2⟩ hs.1)).norm

def offsetTime (z : Contact) (T t : ℝ) := t + (z.T-T)

lemma offset_bounds (ht : t ≤ T) (hz : T ≤ z.T) :
    offsetTime z T t ∈ Icc t z.T := by
  unfold offsetTime
  constructor <;> linarith

lemma match_offsets (hT : |z.T-z'.T| ≤ C) :
    let T := min z.T z'.T
    offsetTime z T a ∈ Icc a (a+C) ∧ offsetTime z' T a ∈ Icc a (a+C) := by
  intro T
  obtain ⟨h₁,h₂⟩ := abs_le.mp hT
  unfold offsetTime T
  rcases le_total z.T z'.T with he|he
  · rw [min_eq_left he]
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [min_eq_right he]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma contact_bound (h : Setup ip B m E b θ I) :
    ∃ K > (0:ℝ), ∀ {n : ℕ}, Leakage.Large p n → ∀ x ∈ ball p B, tiny p B.b b x →
      |(contact p n m x).T-(contact p 0 m x).T| ≤ K*scale p n := by
  obtain ⟨C,hc,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨A,hA,he⟩ := h.endpoint 0 p.h
  refine ⟨A*(C+1),by positivity,?_⟩
  intro n hn x hx hy
  have hh := hn.two
  rw [mul_assoc]
  exact (he hn hc.le (hb n (by omega)) x ⟨trivial,hx⟩ hy).time.trans
    (mul_le_mul_of_nonneg_left (zero_rate_bound p I hc.le n) hA.le)

theorem Slice.shifted_start (ha : Slice H a) :
    ∃ K > (0:ℝ), ∃ M > (0:ℝ), ∀ {n x Z Z' P P' w w'}, Leakage.Large p n →
      tiny p B.b b x → Variation H n x Z P w → Variation H 0 x Z' P' w' →
      a+K*scale p n ≤ H.d →
      let T := firstContact p m n x
      ‖P' (offsetTime (contact p 0 m x) T a) - P (offsetTime (contact p n m x) T a)‖ ≤
        M*scale p n := by
  obtain ⟨K,hK,ht⟩ := contact_bound h
  obtain ⟨L,hL,he⟩ := ha.elapsed
  obtain ⟨C,hC,hg⟩ := ha.strong_gap
  refine ⟨K,hK,L*K+(C+L*K),by positivity,?_⟩
  intro n x Z Z' P P' w w' hn hy r r' hs T
  obtain ⟨h₁,h₂⟩ := match_offsets (a := a) (ht hn x r.member hy)
  have hsub : Icc a (a+K*scale p n) ⊆ Icc a H.d := Icc_subset_Icc_right hs
  have hb := (he r _ (hsub h₁)).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₁.2) hL.le)
  have hb' := (he r' _ (hsub h₂)).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₂.2) hL.le)
  rw [norm_sub_rev] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P' a) _).trans ?_
  rw [add_mul,add_mul,mul_assoc L]
  exact add_le_add hb' ((norm_sub_le_norm_sub_add_norm_sub _ (P a) _).trans
    (add_le_add (hg hn hy r r' a ⟨ha.pos.le,ha.stop⟩ le_rfl) hb))

end FoldExit.Correction
