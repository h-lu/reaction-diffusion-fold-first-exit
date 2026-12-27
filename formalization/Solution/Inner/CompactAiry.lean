module

public import Solution.Inner.ArrivalFamily

@[expose] public section

/-! # Bounded Airy data on any prescribed pre-pole interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}
variable {σ : ℝ}

structure Profile (q : ScalarData) (s L : ℝ) : Prop where
  one : 1 ≤ L
  time : |s| ≤ L
  mean : |q.W s| ≤ L
  log : |logYFun q.k q.ν s| ≤ L
  integral : |q.Z s| ≤ L

lemma Profile.pos (h : Profile q s L) : 0 < L := zero_lt_one.trans_le h.one

lemma profile_left (u : q.bounded K) (hs : s ∈ Icc (-R) (-64)) (hl : 1 ≤ L) (hr : R ≤ L)
    (h₁ : 5*Real.sqrt R ≤ L) (h₂ : (4*K+2)*R^2 ≤ L) (h₃ : leftCost K*R^2 ≤ L) :
    Profile q s L := by
  have hk := u.pos
  have hx : 1 ≤ -s := by linarith only [hs.2]
  have hy : -s ≤ R := by linarith only [hs.1]
  have hz := pow_le_pow_left₀ (zero_le_one.trans hx) hy 2
  have hw := (u.negative hx).2
  have hlog := u.log_left hx
  rw [neg_neg] at hw hlog
  refine ⟨hl,?_,hw.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num)).trans h₁),
    hlog.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans h₂),?_⟩
  · rw [abs_of_nonpos (by linarith only [hs.2] : s ≤ 0)]
    exact hy.trans hr
  rw [neg_sq] at hz
  exact (u.z_left hs.2).trans ((mul_le_mul_of_nonneg_left hz (leftCost_pos hk).le).trans h₃)

def compactLog (σ : ℝ) := (1+radius^2)/σ

lemma profile_right (u : q.bounded K) (h : PoleControl q C) (hσ : 0 < σ)
    (hs : s ∈ Ico (-64) q.pole) (hd : σ ≤ q.pole-s) (hl : 1 ≤ L) (hr : radius ≤ L)
    (h₁ : C/σ ≤ L) (h₂ : compactLog σ+C ≤ L)
    (h₃ : C^2*primitiveCost K C*(1+compactLog σ)/σ^2 ≤ L) : Profile q s L := by
  obtain ⟨hy,_,hw,hlog⟩ := h.values s hs
  obtain ⟨hx,ht⟩ := pole_bounds u hs
  have ha : |Real.log (q.pole-s)| ≤ compactLog σ := (le_div_iff₀' hσ).mpr
    ((mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans (log_radius hx))
  refine ⟨hl,ht.trans hr,le_trans ((le_div_iff₀' hσ).mpr
    ((mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hw)) h₁,
    hlog.trans ((add_le_add ha le_rfl).trans h₂),?_⟩
  have hf := h.primitive u hs
  rw [polePrimitive,abs_mul,abs_of_nonneg (sq_nonneg (q.Y _))] at hf
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le (hd.trans hy) 2)
    (abs_nonneg (q.Z s))
  refine le_trans ((le_div_iff₀' (sq_pos_of_pos hσ)).mpr ?_) h₃
  have hc := primitiveCost_pos u.pos h.pos
  unfold logWeight at hf
  linarith only [hg,mul_le_mul_of_nonneg_left hf (sq_nonneg C),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ C^2*primitiveCost K C by positivity)]

end FoldExit.Inner
