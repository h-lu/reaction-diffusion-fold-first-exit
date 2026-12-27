module

public import Solution.Memory.FrozenShift

@[expose] public section

/-! # Projection of the damped mode into the memory integral -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

def decay (p : Model) (b : ℝ) := μ p 1-2*center p b

def linearTrace (p : Model) (b a t : ℝ) := Real.exp (-decay p b*t) • (a • first)

lemma mode_shift (p : Model) (a b : ℝ) (ht : 0 ≤ t) :
    Real.exp (2*center p b*t) • heat p t (a • first) = linearTrace p b a t := by
  rw [← heatCLM_eq_heat p t ht,map_smul,heatCLM_eq_heat,first_heat p ht,smul_comm a,
    smul_smul,← Real.exp_add,linearTrace,decay,show 2*center p b*t+ -μ p 1*t =
      -(μ p 1-2*center p b)*t by ring]

lemma frozen_continuous (H : LinearFeedback p)
    (h : frozen p 0 g v w y) (W : X) :
    ContinuousOn (fun t => F p 0 0 (y t) W) (Ici 0) := by
  simp only [H.F_eq]
  exact (((continuousOn_const (c := mulXCLM p H.length)).clm_apply h.1.2.1).clm_apply h.1.2.1).sub continuousOn_const

lemma FrozenPair.equation (h : FrozenPair p B m x x' a s y y') (t : ℝ) :
    mild p 0 1 0 (Icc 0 t) (a • first)
      (fun t => F p 0 0 (y t) (down p x.2)-F p 0 0 (y' t) (down p x.2))
      (fun t => y t-y' t) := by
  have hu := h.solution.1
  have hv := h.reference.1
  simp only [proj_zero,h.initial,h.base,← h.common] at hu hv
  have hm := Incoming.mild_sub (mild_mono hu (show Icc (0:ℝ) t ⊆ Ici 0 from Icc_subset_Ici_self))
    (mild_mono hv Icc_subset_Ici_self)
  rw [add_sub_cancel_left] at hm
  exact hm

lemma FrozenPair.force_all (h : FrozenPair p B m x x' a s y y') (H : LinearFeedback p) (t : ℝ) :
    ∀ r ∈ Icc 0 t, ‖F p 0 0 (y r) (down p x.2)-F p 0 0 (y' r) (down p x.2)-
      (2*center p B.b) • (y r-y' r)‖ ≤ Real.exp (-Real.sqrt B.b*r)*(forceFactor H*a^2) :=
  fun _ hr => h.force H hr.1

lemma FrozenPair.difference (h : FrozenPair p B m x x' a s y y') (H : LinearFeedback p)
    (hb : 0 < B.b) (hc : 2*center p B.b ≤ -Real.sqrt B.b) (ht : 0 ≤ t) :
    ‖y t-y' t-linearTrace p B.b a t‖ ≤
      Real.exp (-(Real.sqrt B.b/2)*t)*(2/Real.sqrt B.b*(forceFactor H*a^2)) := by
  have hm := h.equation t
  have hs := (frozen_continuous H h.solution (down p x.2)).sub
    (frozen_continuous H h.reference (down p x.2))
  have hk : 0 ≤ forceFactor H*a^2 := by unfold forceFactor; positivity
  have he := shifted_error (Real.sqrt_pos.mpr hb) hk ht hm (hs.mono Icc_subset_Ici_self)
    hc (h.force_all H t)
  rw [mode_shift p a B.b ht] at he
  exact he

lemma trace_difference (H : LinearFeedback p) (h : x.2 = x'.2) (t : ℝ) :
    memoryTrace p 0 g x y t - memoryTrace p 0 g x' y' t = Q (y t-y' t) := by
  simp only [memoryTrace,h,H.G_eq,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,
    ← QCLM_eq_Q,map_sub]

end FoldExit.Memory
