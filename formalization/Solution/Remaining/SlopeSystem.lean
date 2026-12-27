module

public import Solution.Remaining.BackwardBarrier

@[expose] public section

/-! # Coupled estimates for the mean gap and the difference of squared slopes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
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
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}

structure SlopeSystem (a T δ L : ℝ) (F G : ℝ → ℝ) : Prop where
  time : T-a ≤ 1
  scale : 0 < δ
  pos : 0 < L
  mean : ContinuousOn F (Icc a T)
  square : ContinuousOn G (Icc a T)
  last : |F T| ≤ L*δ
  zero : G T = 0
  rate : ∀ t ∈ Ioo a T, ∃ d e, HasDerivWithinAt F d (Iic t) t ∧
    HasDerivWithinAt G e (Iic t) t ∧ |e| ≤ L*(δ+|F t|) ∧
    |d| *Real.sqrt (T-t) ≤ L*(δ+|F t|+|G t|/(T-t))

variable {S : SlopeSystem a T δ L F G}

lemma SlopeSystem.distance (S : SlopeSystem a T δ L F G) (hs : s ∈ Icc a T) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Ioo s T, |F t| ≤ M) : |G s| ≤ L*(δ+M)*(T-s) := by
  have := S.scale
  have := S.pos
  have he := left_estimate hs.2 (by positivity : 0 ≤ L*(δ+M))
    (S.square.mono (Icc_subset_Icc_left hs.1))
  rw [S.zero,zero_sub,norm_neg,Real.norm_eq_abs] at he
  refine he ?_
  intro t ht
  obtain ⟨_,e,_,he',hh,_⟩ := S.rate t ⟨hs.1.trans_lt ht.1,ht.2⟩
  refine ⟨e,he',?_⟩
  rw [Real.norm_eq_abs]
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb t ht)) S.pos.le)

def exponent (L : ℝ) := 4*(L*(1+L)+1)
lemma exponent_pos (hL : 0 < L) : 0 < exponent L := by unfold exponent; positivity

lemma slope_arithmetic {f g d : ℝ} (hl : 0 < L) (he : 0 < δ) (hr : 0 < r)
    (hm : 0 ≤ M) (hf : |f| ≤ M) (hg : |g| ≤ L*(δ+M)*r)
    (hd : |d| *Real.sqrt r ≤ L*(δ+|f|+|g|/r)) :
    |d| < (δ+M)/2 * (exponent L/(2*Real.sqrt r)) := by
  have hs := Real.sqrt_pos.mpr hr
  have hb := hd.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hf) ((div_le_iff₀ hr).mpr hg)) hl.le)
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [mul_assoc,show exponent L/(2*Real.sqrt r)*Real.sqrt r = exponent L/2
    by field_simp]
  unfold exponent
  linarith only [hb,he,hm]

lemma SlopeSystem.envelope (S : SlopeSystem a T δ L F G) (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc a T, |F t| ≤ M*weight (exponent L) T t)
    (hs : s ∈ Icc a T) :
    |F s| ≤ L*δ + (δ+M)/2*weight (exponent L) T s := by
  let K := exponent L
  have hk : 0 < K := exponent_pos S.pos
  have he := S.scale
  have h₁ : 0 ≤ (δ+M)/2 := by positivity
  refine (backward_abs hs.2 (S.mean.mono (Icc_subset_Icc_left hs.1))
    (W := fun t => (δ+M)/2*weight K T t)
    (continuousOn_const.mul (weight_cont K T).continuousOn) ?_).trans
      (add_le_add S.last (sub_le_self _ (mul_nonneg h₁ (weight_pos _ _ _).le)))
  intro t ht
  have ht' : t ∈ Icc a T := ⟨hs.1.trans ht.1.le,ht.2.le⟩
  obtain ⟨d,e,hf,_,_,hd⟩ := S.rate t ⟨hs.1.trans_lt ht.1,ht.2⟩
  have hw := weight_pos K T t
  have hg := S.distance ht' (mul_nonneg hm hw.le) fun r hr =>
    (hb r ⟨ht'.1.trans hr.1.le,hr.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (weight_anti hk.le T hr.1.le) hm)
  have h' := slope_arithmetic S.pos S.scale (sub_pos.mpr ht.2) (mul_nonneg hm hw.le)
    (hb t ht') hg hd
  refine ⟨d,_,hf,((weight_deriv ht.2 K).const_mul ((δ+M)/2)).hasDerivWithinAt,h'.trans_le ?_⟩
  have hi : δ+M*weight K T t ≤ (δ+M)*weight K T t := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right he.le (weight_one hk.le _ _)) le_rfl
  have hq := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ K/(2*Real.sqrt (T-t)))).trans_eq (by ring)

end FoldExit.Remaining
