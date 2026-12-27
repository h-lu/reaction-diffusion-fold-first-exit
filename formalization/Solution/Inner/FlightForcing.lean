module

public import Solution.Inner.RelativeNormal
public import Solution.Outgoing.InfinitePast

@[expose] public section

/-! # Forcing the frozen stable system with the true transverse path -/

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
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

def normalForce {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M U K N : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  normalCost A U S.Y M*frameCost S J ρ M U K N H A

theorem Flight.forced (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ho : Orbit p n (buildChart ip.rp.fc n) z B o) :
    let g := buildChart ip.rp.fc n
    ForcedPath p n (sectionLinear ip.rp.fc n z o) (sectionForce p n g z o)
      (relativeNormal g r e) (relativeStart ip n z w e a r)
      (normalForce S J B.ρ M U K N H A*a^12) := by
  intro g
  have hn := normalCost_nonneg A (zero_le_one.trans h.surface.one) S.hY.le h.uniform.pos.le
  have hf := zero_le_one.trans (frame_cost S J B.ρ M U K N H A).1
  have ha := h.powers.pos
  refine ⟨sub_nonpos.mpr h.reached.le,by unfold normalForce; positivity,h.relative_continuous,
    fun _ hs => (h.relative_data hs).1,fun _ hs => (h.relative_data hs).2.1,?_⟩
  intro s hs
  have ht := shift_segment (Ioo_subset_Icc_self hs)
  have hx := (h.physical_data (h.segment ht).1).1
  obtain ⟨V,q,hv,_⟩ := h.actual hx
  obtain ⟨W,hw,hl⟩ := h.toEntry.fast_velocity ⟨(h.toLate.time hx).2,hx.1⟩
  obtain ⟨_,D',hd,hy⟩ := normal_equation h.he.1 q.invariant hw hl hv
  have hc := h.close_frame hP ho ht q
  rw [add_sub_cancel_right] at hc
  have hu := hc.normal_error h.surface A
    (h.red.field z.T (right_mem_Icc.mpr h.red.red.1.le)).graph (h.uniform.terminal h.red h.hb.1)
  refine ⟨_,shifted_rates (g:=g) (r:=r) (e:=e) (s:=s) hd hy,?_⟩
  exact hu.trans_eq (mul_assoc _ _ _).symm

end FoldExit.Inner
