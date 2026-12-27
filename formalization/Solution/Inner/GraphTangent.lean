module

public import Solution.Incoming.ContactData

@[expose] public section

/-! # The two partial derivatives of the moving graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {g : Chart} {s t e a b K : ℝ}
    {u v V W f w y : X} {r : Run}

def surface (g : Chart) (x : ℝ × X) := g.U x.1 x.2

lemma surface_a (hd : DifferentiableAt ℝ (surface g) (a,v)) :
    deriv (fun y => g.U y v) a = fderiv ℝ (surface g) (a,v) (1,0) :=
  (hd.hasFDerivAt.comp_hasDerivAt (l := surface g) a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))).deriv

lemma surface_v (hd : DifferentiableAt ℝ (surface g) (a,v)) (V : X) :
    fderiv ℝ (g.fluct a) v V = fderiv ℝ (surface g) (a,v) (0,V) := by
  have h := (hd.hasFDerivAt.comp (g := surface g) (f := fun w : X => (a,w)) v
    ((hasFDerivAt_const a v).prodMk (hasFDerivAt_id v))).fderiv
  change fderiv ℝ (fun w => flat a+g.fluct a w) v = _ at h
  rw [fderiv_const_add] at h
  exact congrArg (fun L : X →L[ℝ] X => L V) h

lemma surface_path (hi : invariantAt p n g (avg (r.u t)) (r.v t))
    (ha : HasDerivWithinAt (fun s => avg (r.u s)) a (Iic t) t)
    (hv : HasDerivWithinAt r.v (e • V) (Iic t) t) :
    let b := avg (r.u t)
    let v := r.v t
    HasDerivWithinAt (fun s => g.U (avg (r.u s)) (r.v s))
      (a • deriv (fun z => g.U z v) b + e • fderiv ℝ (g.fluct b) v V) (Iic t) t := by
  intro b v
  have h : DifferentiableAt ℝ (surface g) (b,v) :=
    hi.2.2.2.2.1.differentiableAt (by norm_num)
  refine (h.hasFDerivAt.comp_hasDerivWithinAt (l := surface g) t (ha.prodMk hv)).congr_deriv ?_
  rw [show (a,e • V) = a • ((1:ℝ),(0:X)) + e • ((0:ℝ),V) by simp,
    map_add,map_smul,map_smul,surface_a h,surface_v h]

lemma mean_fast (hu : HasDerivWithinAt r.u W (Iic t) t)
    (hl : lap p (r.u t) (W-f)) :
    HasDerivWithinAt (fun s => avg (r.u s)) (avg f) (Iic t) t := by
  have h₀ := hl 0
  rw [mu_zero,neg_zero,zero_mul,lp.coeFn_sub,Pi.sub_apply] at h₀
  exact (avgCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).congr_deriv (sub_eq_zero.mp h₀)

def normal (g : Chart) (e : ℝ) (u v : X) :=
  e⁻¹ • (u - g.U (avg u) v)

def reactionStep (p : Model) (n : ℕ) (g : Chart) (e : ℝ) (u v : X) :=
  e⁻¹ • (F p n e u v - F p n 0 (g.U (avg u) v) v)

def normalSource (p : Model) (n : ℕ) (g : Chart) (e : ℝ) (u v V : X) :=
  transverse g (avg u) v (reactionStep p n g e u v) - fderiv ℝ (g.fluct (avg u)) v V

end FoldExit.Inner
