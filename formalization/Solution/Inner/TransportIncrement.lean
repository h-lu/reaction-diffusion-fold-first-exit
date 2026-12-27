module

public import Solution.Inner.ExitTime

public section

/-! # A slow increment estimated from the modulus of its initial displacement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}

lemma transport_increment {u P₀ G₁ : ℝ → X} {v₀ : X} (hst : s ≤ t)
    (hm : mild p n 1 s (Icc s t) w G₁ u)
    (hc : ContinuousOn G₁ (Icc s t)) (hl : lap p v V)
    (hd : ∀ y ∈ Icc s t, ∃ W, HasDerivAt P₀ W y ∧ ‖heat p (t-y) (V+G₁ y)-W‖ ≤ C)
    (h₀ : ‖u s-v-v₀‖ ≤ L) (hv : ‖heat p (t-s) v₀-v₀‖ ≤ R) :
    ‖(u t-v-P₀ t)-(u s-v-P₀ s)‖ ≤ 2*L+R+C*(t-s) := by
  let f := fun y => P₀ y+(v₀-P₀ s)
  have hf : ContinuousOn f (Icc s t) := fun y hy =>
    ((hd y hy).choose_spec.1.add_const _).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun y => C*y) (Icc s t) := continuousOn_const.mul continuousOn_id
  have ht := transport_estimate hst hm hc hl hf hg (by
    intro y hy
    obtain ⟨W,hw,hb⟩ := hd _ (Ioo_subset_Icc_self hy)
    exact ⟨_,_,hw.add_const _,(hasDerivAt_id' y).const_mul C,by rw [mul_one]; exact hb⟩)
  rw [show f s=v₀ by unfold f; abel] at ht
  rw [show u t-v-P₀ t-(u s-v-P₀ s)=u t-v-f t-(u s-v-v₀) by unfold f; abel]
  refine (norm_sub_le _ _).trans ?_
  linarith only [ht,h₀,hv]

lemma heat_combination {u F₀ R₀ : X} (hd : 0 ≤ d)
    (hv : ‖heat p d V-V‖ ≤ K) (hf : ‖heat p d F₀-F₀‖ ≤ C)
    (hu : ‖heat p d u-u‖ ≤ L) (hr : ‖u-F₀-R₀‖ ≤ M) :
    ‖heat p d (V-F₀+u)-(V+R₀)‖ ≤ K+C+L+M := by
  have he : heat p d (V-F₀+u)-(V+R₀) =
      (heat p d V-V)-(heat p d F₀-F₀)+(heat p d u-u)+(u-F₀-R₀) := by
    simp only [← heatCLM_eq_heat p d hd,map_sub,map_add]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hv hf)) hu)) hr)

end FoldExit.Inner
