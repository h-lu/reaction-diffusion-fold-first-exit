module

public import Solution.Inner.OrbitFrame

@[expose] public section

/-! # Left coordinate equations in time relative to the first hit -/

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

def relativeNormal (g : Chart) (r : Run) (e s : ℝ) :=
  normalPath g r e (s+r.t)

def relativeStart (ip : IncomingParams p) (n : ℕ) (z : Contact) (w : X) (e a : ℝ) (r : Run) :=
  flightStart ip n z w e a-r.t

lemma shift_segment (hs : s ∈ Icc (relativeStart ip n z w e a r) 0) :
    s+r.t ∈ Icc (flightStart ip n z w e a) r.t := by
  unfold relativeStart at hs
  exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

lemma Flight.relative_data (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hs : s ∈ Icc (relativeStart ip n z w e a r) 0) :
    let y := relativeNormal (buildChart ip.rp.fc n) r e s
    avg y = 0 ∧ proj n y = y ∧ ‖y‖ ≤ S.Y := by
  intro y
  have ht := (h.physical_data (h.segment (shift_segment hs)).1).1
  obtain ⟨V,q,hv,_⟩ := h.actual ht
  obtain ⟨W,hw,hl⟩ := h.toEntry.fast_velocity ⟨(h.toLate.time ht).2,ht.1⟩
  have hp := ((h.stopped.mild ht.1).1.2.2 _ (right_mem_Icc.mpr (h.toLate.time ht).2.le)).1
  refine ⟨(normal_equation h.he.1 q.invariant hw hl hv).1,?_,q.bound⟩
  unfold y relativeNormal normalPath normal
  rw [← projCLM_eq_proj,map_smul,map_sub,projCLM_eq_proj,projCLM_eq_proj,hp,q.invariant.2.1]

lemma Flight.relative_continuous (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    ContinuousOn (relativeNormal (buildChart ip.rp.fc n) r e)
      (Icc (relativeStart ip n z w e a r) 0) := by
  refine (normal_continuous h.toEntry).comp (f := fun s => s+r.t)
    (continuousOn_id.add continuousOn_const) ?_
  intro s hs
  have ht := (h.physical_data (h.segment (shift_segment hs)).1).1
  exact ⟨(h.toLate.time ht).2.le,ht.1⟩

lemma shifted_rates (hd : HasDerivWithinAt (normalPath g r e) V (Iic (s+r.t)) (s+r.t))
    (hl : lap p (normalPath g r e (s+r.t)) (V-v)) :
    hasRates p (relativeNormal g r e) s v := by
  have hx : MapsTo (fun t => t+r.t) (Iic s) (Iic (s+r.t)) := fun _ ht =>
    add_le_add (show _ ≤ s from ht) le_rfl
  have ht := hd.scomp s ((hasDerivAt_id' s).add_const r.t).hasDerivWithinAt hx
  rw [one_smul] at ht
  exact hasRates.of_lap ht hl

end FoldExit.Inner
