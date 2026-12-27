module

public import Solution.Inner.OrbitDistance

public section

/-! # The outgoing flight lasts long enough to erase the start-up transient -/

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
variable {o : ℝ → ℝ} {Q : ℝ}

lemma inverse_elapsed {f : ℝ → ℝ} (hst : s ≤ t)
    (hf : ∀ y ∈ Icc s t, 0 < f y ∧ DifferentiableAt ℝ f y ∧ deriv f y ≤ N*f y^2) :
    (f s)⁻¹-(f t)⁻¹ ≤ N*(t-s) := by
  have hd : ∀ y ∈ Icc s t, HasDerivAt (fun x => -(f x)⁻¹) (deriv f y/f y^2) y :=
    fun y hy => ((((hf y hy).2.1.hasDerivAt.inv (hf y hy).1.ne').neg).congr_deriv (by ring))
  have hc : ContinuousOn (fun x => -(f x)⁻¹) (Icc s t) :=
    fun y hy => (hd _ hy).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x => N*x) (Icc s t) := continuousOn_const.mul continuousOn_id
  have hu := scalar_majorant hst hc hg (by
    intro y hy
    have hy' := Ioo_subset_Icc_self hy
    refine ⟨_,_,hd y hy',(hasDerivAt_id' y).const_mul N,?_⟩
    rw [mul_one]
    exact (div_le_iff₀ (sq_pos_of_pos (hf _ hy').1)).mpr (hf _ hy').2.2)
  linarith only [hu]

lemma Flight.duration (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ha : 16*a^16 ≤ B.ρ/2) :
    (16*a^16)⁻¹ ≤ 4*N*(r.t-flightStart ip n z w e a) := by
  let g := buildChart ip.rp.fc n
  let s := flightStart ip n z w e a
  have hs : s ≤ r.t := h.reached.le
  have hi := inverse_elapsed (f := offset g z r) (N := 4*N) hs (fun y hy =>
    ⟨(h.active hy).1.1,(h.active hy).2.1,h.upper hP hy⟩)
  have hp := h.powers.pos
  have hv := inv_anti₀ (h.active (left_mem_Icc.mpr hs)).1.1 h.offset_bounds.2
  have he : offset g z r r.t = lastGap g z B := by unfold offset lastGap; rw [h.hit]
  have ht := inv_anti₀ (by positivity : 0 < 16*a^16) (ha.trans h.gap.1)
  rw [he] at hi
  rw [show (8*a^16)⁻¹ = 2*(16*a^16)⁻¹ by field_simp; ring] at hv
  unfold g s at hi
  linarith only [hi,hv,ht]

end FoldExit.Inner
