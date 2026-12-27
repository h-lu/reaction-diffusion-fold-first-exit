module

public import Solution.Tails.CappedSum

@[expose] public section

/-! # Four more derivatives below the cutoff on the forced component -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}

def ratio (p : Model) := 1 + 1/μ p 1

lemma ratio_pos (p : Model) : 0 < ratio p :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg zero_le_one (mu_nonneg _ _))

lemma ratio_bound (hL : 0 < p.L) (hi : 0 < i) :
    q p i ≤ ratio p * μ p i := by
  have hm := mu_pos hL one_pos
  rw [ratio,add_mul,one_mul,one_div,inv_mul_eq_div,q,add_comm (μ p i)]
  exact add_le_add_left ((one_le_div hm).mpr (mu_one_le hi)) _

lemma forced_cap (hL : 0 < p.L) (hN : 0 < N) (ht : 0 ≤ t)
    (h : mild p n 1 0 (Icc 0 t) w f u) (hw : Sob p k w C) (hu : Sob p k (u t) C)
    (hf : ∀ s ∈ Icc 0 t, Sob p k (f s) C) :
    Sob p (k+4) (proj N (u t - heat p t w)) ((C+C+2*(C*ratio p))*q p N) := by
  have hc := hw.nn
  apply capped_proj (sob_sub hu (sob_heat hw ht)) (mul_nonneg hc (ratio_pos p).le) _ hN
  intro i hi
  have hh := high_forced hL hi one_pos ht hc h
    (fun s hs => by rw [one_mul]; exact high_bound (hf s hs) i)
  rw [sub_zero,one_mul] at hh
  refine hh.mono ?_
  rw [div_le_div_iff₀ (mu_pos hL hi) (q_pos p i),mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_bound hL hi) hc

lemma heat_four (k : ℕ) : ∃ L > (0:ℝ), ∀ {p : Model} {w : X} {C t : ℝ},
    0 < t → Sob p k w C → Sob p (k+4) (heat p t w) (L*(1+t⁻¹^2)*C) := by
  obtain ⟨L,hL,h⟩ := normS_heat_smooth (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨L,hL,?_⟩
  intro p w C t ht hw
  obtain ⟨hs,hc⟩ := sob_iff.mp hw
  obtain ⟨hh,hb⟩ := h p t ht _ w hs
  rw [show (4:ℝ)/2 = ↑(2:ℕ) by norm_num,Real.rpow_neg ht.le,Real.rpow_natCast,← inv_pow] at hb
  rw [sob_iff,show (↑(k+4:ℕ):ℝ)+1 = (k:ℝ)+1+4 by push_cast; ring]
  exact ⟨hh,hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))⟩

def capCost (p : Model) (N : ℕ) (t : ℝ) := 1+t⁻¹^2+q p N

lemma below_cutoff (hL : 0 < p.L) (hc : 0 ≤ C) (k : ℕ) :
    ∃ A > (0:ℝ), ∀ {n N : ℕ} {t : ℝ} {w : X} {f u : ℝ → X}, 0 < t → 0 < N →
      mild p n 1 0 (Icc 0 t) w f u → Sob p k w C → Sob p k (u t) C →
      (∀ s ∈ Icc 0 t, Sob p k (f s) C) → Sob p (k+4) (proj N (u t)) (A*capCost p N t) := by
  obtain ⟨L,hL',hh⟩ := heat_four k
  have hr := ratio_pos p
  let K := C+C+2*(C*ratio p)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨1+L*C+K,by positivity,?_⟩
  intro n N t w f u ht hN h hw hu hf
  have hb := sob_add (sob_proj (hh ht hw) N) (forced_cap hL hN ht.le h hw hu hf)
  rw [← projCLM_eq_proj,← projCLM_eq_proj,← map_add,add_sub_cancel,projCLM_eq_proj] at hb
  refine hb.mono ?_
  change L*(1+t⁻¹^2)*C + K*q p N ≤ _
  rw [mul_right_comm L,capCost,add_mul (1+L*C)]
  have hq := q_pos p N
  exact add_le_add (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right hq.le) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hk)

end FoldExit.Tails
