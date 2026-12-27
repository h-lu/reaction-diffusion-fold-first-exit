module

public import Solution.Inner.SpatialWindow

@[expose] public section

/-! # Velocity and source bounds on the stopped run -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

def actualRate (A : OperatorWindow ip) (b : ℝ) := A.V*(1+(b/4)⁻¹)

lemma actualRate_pos (A : OperatorWindow ip) (hb : 0 < B.b) : 0 < actualRate A B.b := by
  have := A.hV
  unfold actualRate
  positivity

def actualHeat (H : SpatialWindow ip) (A : OperatorWindow ip) (b : ℝ) :=
  H.C*(1+H.K^2+(2*ip.R_inc+(actualRate A b+slowSize ip))^2)

lemma actualHeat_pos (H : SpatialWindow ip) (A : OperatorWindow ip) (b : ℝ) :
    0 < actualHeat H A b := by
  have := H.hC
  unfold actualHeat
  positivity

lemma actual_velocity (h : Entry S J q₀ n e x z r) (A : OperatorWindow ip)
    (he : e < A.E) (hb : e ≤ B.b/8) (ht : B.b/4 ≤ e*t) (ht' : t ≤ r.t) :
    2 ≤ t ∧ ∃ V, HasDerivWithinAt r.v (e • V) (Iic t) t ∧ proj n V = V ∧
      lap p (r.v t) (V - G p n e (r.u t) (r.v t)) ∧ ‖V‖ ≤ actualRate A B.b := by
  have h₂ : 2 ≤ t := le_of_mul_le_mul_left (by linarith only [ht,hb]) h.he.1
  obtain ⟨V,hd,hp,hl,hv⟩ := h.slow_velocity A he ⟨by linarith only [h₂],ht'⟩ h₂
  have hb' := h.hb.1
  exact ⟨h₂,V,hd,hp,hl,hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity) ht)) A.hV.le)⟩

lemma actual_heat (h : Entry S J q₀ n e x z r) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (he : e < A.E) (he' : e ≤ H.E) (hb : e ≤ B.b/8) (ht : B.b/4 ≤ e*t) (ht' : t ≤ r.t) :
    heatBound p (G p n e (r.u t) (r.v t)) (actualHeat H A B.b) := by
  obtain ⟨h₂,V,_,_,hl,hv⟩ := actual_velocity h A he hb ht ht'
  have hs : e ∈ Icc 0 ip.e_safe := ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
  obtain ⟨hu,hw⟩ := h.small_fields t ⟨by linarith only [h₂],ht'⟩
  obtain ⟨hm,hv'⟩ := h.stopped.mild ht'
  have hf := H.fast hs (by linarith only [h₂]) hm hv'.2.1
    (fun s hx => h.small_fields s ⟨hx.1,hx.2.trans ht'⟩)
  have hg := spatial_lap hl hw.le ((norm_sub_le _ _).trans
    (add_le_add hv (slowSize_bound ip n hs hu hw)))
  exact (H.slow n e _ _ _ _ ⟨h.he.1.le,he'⟩ hu hw hf hg).heat

end FoldExit.Inner
