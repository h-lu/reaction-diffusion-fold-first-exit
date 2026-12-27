module

public import Solution.Outgoing.FlightInverse
public import Solution.Outgoing.FrozenQuadratures

public section

/-! # Existence of the outgoing orbit in physical fast time -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b C x t : ℝ} {f T o : ℝ → ℝ}
variable {p : Model} {n : ℕ} {g : Chart} {z : Contact} {B : Box} {w : X} {m : Family}
    {ip : IncomingParams p} {E c : ℝ}

theorem outgoing_orbit (hab : a < b) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (h₀ : f a = 0) (hp : ∀ x ∈ Ioc a b, 0 < f x) :
    ∃ o : ℝ → ℝ, o 0 = b ∧ Tendsto o atBot (𝓝 a) ∧
      ∀ t ≤ 0, o t ∈ Ioc a b ∧ HasDerivWithinAt o (f (o t)) (Iic 0) t := by
  choose! o ho hi using fun t (ht : t ≤ 0) => time_onto hab hf h₀ hp ht
  have h : FlightInverse (flightTime f b) o a b :=
    ⟨flightTime_strict hf hp,intervalIntegral.integral_same,ho,hi⟩
  exact ⟨o,h.section,h.limit,fun t ht => ⟨ho t ht,
    h.deriv ht (flightTime_deriv hf hp (ho t ht)) (hp _ (ho t ht))⟩⟩

theorem section_orbit (hL : 0 < p.L) (hc : chartOK p n g B)
    (hr : reduced p n g z w) (hs : simple p n g z B c) :
    let a := critical g z
    ∃ o : ℝ → ℝ, o 0 = B.ρ ∧ Tendsto o atBot (𝓝 a) ∧
      ∀ t ≤ 0, o t ∈ Ioc a B.ρ ∧ HasDerivWithinAt o (speed p n g (o t) z.v) (Iic 0) t := by
  obtain ⟨_,_,ha,_,_,_,_,_,_,hp⟩ := hs
  have hv := hr.2.2.1 z.T (right_mem_Icc.mpr hr.1.le)
  have he : g.low z.v = critical g z := hv.2.2.2.2.2.1 hr.2.2.2.2.2.1
  have hz : speed p n g (critical g z) z.v = 0 := by rw [← he]; exact hv.2.2.1
  exact outgoing_orbit (f := fun x => speed p n g x z.v) ha
    (fun _ hx => (smooth_section (z := z) hL hc hv he hx).1) hz hp

end FoldExit.Outgoing
