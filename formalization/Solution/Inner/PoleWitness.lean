module

public import Solution.Inner.LogAmplitude

public section

/-! # The contact datum gives the very same pole limit as the prescribed integrand -/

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

lemma FoldPoint.pole_witness {fc : FoldChartParams p} (j : FoldPoint fc n z)
    (H : VelocityBounds fc C) (w : X) (T : ℝ) :
    let g := buildChart fc n
    let q := ScalarData.ofContact fc n z w
    innerSource p n g z q.χ → q.bounded K → q.poleLimit T →
      polePart p n g z standardAiry w T := by
  intro g q hx u ht
  have hm : deriv (fun a => fderiv ℝ (speed p n g a) z.v z.V) (critical g z) = q.m :=
    (j.constants H).2.2.2.2
  have he : airyIntegrand p n g z standardAiry w q.χ =
      scalarIntegrand q.k q.ν q.c q.m q.d q.b q.χ := by
    funext s
    rw [airyIntegrand_eq_scalar,hm]
    rfl
  obtain ⟨hw,δ,⟨hδ,_⟩,_,_,_,_,hb⟩ := wFun_pole_bounds u.kpos u.npos
  refine ⟨q.χ,hx,?_,hw,?_,?_⟩
  · intro s hs
    rw [he]
    exact scalarIntegrand_integrableOn_Iic u.kpos u.npos hs
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self q.pole hδ)] with s hs
    have hr : 0 < delayOf q.k q.ν - s := sub_pos.mpr hs.2
    have hk := u.kpos
    exact lt_of_lt_of_le (by positivity) (hb s ⟨hs.1.le,hs.2⟩).2.2.1
  rw [he]
  exact ht

end FoldExit.Inner
