module

public import Solution.Inner.FrozenSource
public import Solution.Airy.PoleLimit

@[expose] public section

/-! # The unshifted inner clock and the slow Airy approximation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {n : ℕ} {s t e k ν₀ x M a b c m r h : ℝ} {z : Contact}
    {v V q w : X} {g : Chart}

def slowTime (z : Contact) (e s : ℝ) := z.T + η e ^ 2 * s

def fastTime (z : Contact) (e s : ℝ) := slowTime z e s / e

def indexAt (z : Contact) (e θ : ℝ) := (θ-z.T)/(η e ^ 2)

lemma eta_positive (he : 0 < e) : 0 < η e := Real.rpow_pos_of_pos he _

lemma fastTime_eq (z : Contact) (he : 0 < e) (s : ℝ) :
    fastTime z e s = z.T/e+s/η e := by
  have hp := eta_positive he
  rw [fastTime,slowTime,add_div]
  congr 1
  field_simp
  linear_combination s * eta_cube he

lemma fastTime_monotone (z : Contact) (he : 0 < e) : StrictMono (fastTime z e) := by
  intro s t h
  rw [fastTime_eq z he,fastTime_eq z he]
  have hp := eta_positive he
  gcongr

lemma fastTime_deriv (z : Contact) (he : 0 < e) (s : ℝ) :
    HasDerivAt (fastTime z e) (η e)⁻¹ s := by
  rw [show fastTime z e = fun t => z.T/e+t/η e from funext (fastTime_eq z he)]
  exact (((hasDerivAt_id' s).div_const (η e)).const_add _).congr_deriv (one_div _)

lemma index_slowTime (z : Contact) (he : 0 < e) (s : ℝ) :
    indexAt z e (slowTime z e s) = s := by
  have hp := eta_positive he
  rw [indexAt,slowTime,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]

lemma slowTime_index (z : Contact) (he : 0 < e) (θ : ℝ) :
    slowTime z e (indexAt z e θ) = θ := by
  have hp := eta_positive he
  rw [slowTime,indexAt,mul_div_cancel₀ _ (by positivity),add_sub_cancel]

def airyLog (k ν₀ e s : ℝ) :=
  -ell e / (2*k) - logYFun k ν₀ s / k

def airyField (k ν₀ e : ℝ) (w q : X) (s : ℝ) :=
  w + airyLog k ν₀ e s • q

def trialField (k ν₀ e : ℝ) (z : Contact) (w q : X) (θ : ℝ) :=
  (θ-z.T) • z.V + e • airyField k ν₀ e w q (indexAt z e θ)

lemma airyLog_deriv (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) :
    HasDerivAt (airyLog k ν₀ e) (wFun k ν₀ s) s := by
  refine (((hasDerivAt_logYFun hk hν hs).div_const k).const_sub (-ell e/(2*k))).congr_deriv ?_
  field_simp

end FoldExit.Inner
