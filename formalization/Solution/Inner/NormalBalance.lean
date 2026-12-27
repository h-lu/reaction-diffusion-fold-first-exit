module

public import Solution.Inner.GraphTangent

public section

/-! # Exact equation for the scaled transverse error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {g : Chart} {s t e a b K : ℝ}
    {u v V W f w y : X} {r : Run}

lemma normal_identity (he : 0 < e) (w f h D B : X) :
    e⁻¹ • (w - (avg f • D + e • B)) -
      ((e⁻¹ • (f - h) - avg (e⁻¹ • (f-h)) • D) - B) =
      e⁻¹ • (w-f-(avg h • D-h)) := by
  have h₁ : avg (e⁻¹ • (f-h)) = e⁻¹*(avg f-avg h) := by
    simp only [avg,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply]
  rw [h₁,mul_smul,sub_smul]
  simp only [smul_add,smul_sub,inv_smul_smul₀ he.ne']
  abel

lemma lap_rescale {x y a b : X} (hx : lap p x a) (hy : lap p y b) (c : ℝ) :
    lap p (c • (x-y)) (c • (a-b)) := by
  intro j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply,hx j,hy j]
  ring

lemma normal_equation (he : 0 < e)
    (hi : invariantAt p n g (avg (r.u t)) (r.v t))
    (hu : HasDerivWithinAt r.u W (Iic t) t)
    (hl : lap p (r.u t) (W - F p n e (r.u t) (r.v t)))
    (hv : HasDerivWithinAt r.v (e • V) (Iic t) t) :
    let y := fun s => normal g e (r.u s) (r.v s)
    avg (y t) = 0 ∧ ∃ d, HasDerivWithinAt y d (Iic t) t ∧
      lap p (y t) (d - normalSource p n g e (r.u t) (r.v t) V) := by
  intro y
  have hd := surface_path hi (mean_fast hu hl) hv
  refine ⟨?_,_,(hu.sub hd).const_smul e⁻¹,?_⟩
  · have hm := hi.1
    unfold avg at hm
    simp only [y,normal,avg,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply,
      hm,sub_self,mul_zero]
  unfold normalSource transverse reactionStep
  rw [normal_identity he]
  exact lap_rescale hl hi.2.2.2.2.2 e⁻¹

lemma reaction_eq (he : 0 < e) :
    avg (F p n e u v) = speed p n g (avg u) v + e * avg (reactionStep p n g e u v) := by
  simp only [speed,reactionStep,avg,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.coeFn_sub,Pi.sub_apply,mul_inv_cancel_left₀ he.ne']
  ring

lemma normal_eq (he : 0 < e) :
    u - g.U (avg u) v = e • normal g e u v :=
  (smul_inv_smul₀ he.ne' _).symm

end FoldExit.Inner
