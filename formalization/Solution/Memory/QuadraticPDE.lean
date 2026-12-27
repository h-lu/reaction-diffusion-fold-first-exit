module

public import Solution.Memory.SelectedTime

@[expose] public section

/-! # Exact nonlinearities in the PDE example with linear feedback -/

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

structure LinearFeedback (p : Model) : Prop where
  length : 0 < p.L
  order : 1 ≤ p.h
  fast : p.H = 0
  slow : p.g = (fun z => z.1)

lemma pack (hL : 0 < p.L) {f : ℝ → ℝ} (h : ∀ x ∈ domK p, f x = value p v x) :
    bundle (analysis p f) = v := by
  have ht : analysis p f = v := by
    funext j
    rw [← analysis_value_eq hL v j]
    unfold analysis
    congr 2
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [uIcc_of_le (by linarith only [hL])] at hx
    exact congrArg (· * mode p j x) (h x hx)
  rw [ht]
  exact Subtype.ext (bundle_ext_of_mem v.property)

lemma LinearFeedback.G_eq (H : LinearFeedback p) (v w : X) :
    G p 0 0 v w = flat (-1) + Q v := by
  rw [G,proj_zero,pointwise,H.slow,pack (v:=v) H.length (fun _ _ => rfl)]

lemma LinearFeedback.F_eq (H : LinearFeedback p) (v w : X) :
    F p 0 0 v w = mulXCLM p H.length v v - w := by
  rw [F,proj_zero,pointwise]
  refine pack H.length ?_
  intro x hx
  rw [Model.f,H.fast,Pi.zero_apply,add_zero,value_sub' H.length,mulXCLM_apply,
    value_mulX H.length _ _ hx,sq]

lemma LinearFeedback.remainder (H : LinearFeedback p) (v w ξ : X) (a : ℝ) :
    F p 0 0 v ξ-F p 0 0 w ξ-(2*a) • (v-w) =
      mulXCLM p H.length ((v-flat a)+(w-flat a)) (v-w) := by
  rw [H.F_eq,H.F_eq,sub_sub_sub_cancel_right,map_add,map_sub,map_sub]
  simp only [add_apply,sub_apply,map_sub,
    mulXCLM_apply,mulX_flat p H.length,mulX_comm p w v]
  rw [two_mul,add_smul,smul_sub]
  abel

end FoldExit.Memory
