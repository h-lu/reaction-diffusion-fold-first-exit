module

public import Solution.Memory.SignalPair

@[expose] public section

/-! # A quadratic bound for the forcing in the shifted frozen problem -/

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

structure FrozenPair (p : Model) (B : Box) (m : Family) (x x' : Input)
    (a s : ℝ) (y y' : ℝ → X) : Prop extends SignalPair p B m x x' a s where
  solution : frozen p 0 (m.graph 0) (down p x.1) (down p x.2) y
  reference : frozen p 0 (m.graph 0) (down p x'.1) (down p x'.2) y'
  close : ∀ t ≥ 0, ‖y t-(m.graph 0).lower (down p x.2)‖ ≤ Real.exp (-Real.sqrt B.b*t)*(2*a)
  close' : ∀ t ≥ 0, ‖y' t-(m.graph 0).lower (down p x.2)‖ ≤ Real.exp (-Real.sqrt B.b*t)*a

lemma frozen_pair (H : LayerBox ip B m E) (h : SignalPair p B m x x' a s)
    (hx : x ∈ ball p B) (hx' : x' ∈ ball p B)
    (hy : frozen p 0 (m.graph 0) (down p x.1) (down p x.2) y)
    (hy' : frozen p 0 (m.graph 0) (down p x'.1) (down p x'.2) y') :
    FrozenPair p B m x x' a s y y' := by
  refine ⟨h,hy,hy',?_,?_⟩
  · intro t ht
    have hf := frozen_distance H hx hy ht
    simp only [proj_zero,h.initial] at hf
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [add_sub_right_comm,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
      exact h.lower
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.fast,first_norm,mul_one]
  intro t ht
  have hf := frozen_distance H hx' hy' ht
  simp only [proj_zero,h.base,← h.common] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le h.lower)
    (Real.exp_pos _).le)

lemma FrozenPair.distance (h : FrozenPair p B m x x' a s y y') (ht : 0 ≤ t) :
    let u := flat (center p B.b)
    ‖(y t-u)+(y' t-u)‖ ≤ 5*a ∧ ‖y t-y' t‖ ≤ Real.exp (-Real.sqrt B.b*t)*(3*a) := by
  intro u
  let v := (m.graph 0).lower (down p x.2)
  have ha := h.fast.le
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.sqrt_nonneg B.b)) ht)
  have h₁ := (h.close t ht).trans (mul_le_of_le_one_left (by positivity) he)
  have h₂ := (h.close' t ht).trans (mul_le_of_le_one_left ha he)
  have hf := norm_sub_le_norm_sub_add_norm_sub (y t) v (y' t)
  rw [norm_sub_rev v] at hf
  refine ⟨(norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add h₁ h.lower))
    ((norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add h₂ h.lower))).trans_eq
      (by ring)),hf.trans ((add_le_add (h.close t ht) (h.close' t ht)).trans_eq (by ring))⟩

def forceFactor (H : LinearFeedback p) := 15*‖mulXCLM p H.length‖

lemma FrozenPair.force (h : FrozenPair p B m x x' a s y y') (H : LinearFeedback p)
    (ht : 0 ≤ t) :
    let w := down p x.2
    ‖F p 0 0 (y t) w-F p 0 0 (y' t) w-(2*center p B.b) • (y t-y' t)‖ ≤
      Real.exp (-Real.sqrt B.b*t)*(forceFactor H*a^2) := by
  intro w
  obtain ⟨h₁,h₂⟩ := h.distance ht
  have ha := h.fast
  rw [H.remainder]
  refine ((mulXCLM p H.length).le_opNorm₂ _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (norm_nonneg (mulXCLM p H.length))) h₂
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold forceFactor
  ring

end FoldExit.Memory
