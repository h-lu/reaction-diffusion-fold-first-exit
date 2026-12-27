module

public import Solution.CoeffError.SlowDerivative

@[expose] public section

/-! # The critical eigenvector and differentiated source at arbitrary spatial order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}

abbrev nullAt (ip : IncomingParams p) (n : ℕ) (z : Contact) := phi (buildChart ip.rp.fc n) z
abbrev slopeAt (ip : IncomingParams p) (n : ℕ) (z : Contact) := psi p n (buildChart ip.rp.fc n) z

structure Tangents (ip : IncomingParams p) (n : ℕ) (z : Contact) : Prop where
  domain : SmoothGraph.base ip.rp.fc n z ∈ Inner.domain ip.rp.fc.fb.gp
  safe : FoldExit.safe p 0 (shapeAt ip n z) z.v
  null : lap p (nullAt ip n z)
    (-(fderiv ℝ (fun u => F p n 0 u z.v) (shapeAt ip n z) (nullAt ip n z)))
  slope : slopeAt ip n z =
    fderiv ℝ (fun u => G p n 0 u z.v) (shapeAt ip n z) (nullAt ip n z)

lemma tangents (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B) :
    Tangents ip n (contact p n m x) := by
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  have hc : chartOK p n g B := by rw [show g = m.graph n by rw [h.H.graph]]; exact h.H.charts n
  have hw := input_red h.H n hx
  have he := contact_equilibrium hw
  have hi : invariantAt p n g (critical g z) z.v := (hc.2.2.2.2.2.2 _ he.inside _ he.coord).1
  have hn := (eigen_zero_phi ip.rp.fc n z (B := B) hc.1 hc.2.1 he.inside
    hw.red.2.2.2.2.2.1).2
  rw [zero_smul,zero_sub] at hn
  have h₁ := sourceSlope_eq ip.rp.fc.fb.hL hi
  exact ⟨(Frame.contact hw).valid,hi.2.2.2.1,hn,h₁.1.symm.trans h₁.2⟩

lemma Tangents.size (h : Tangents ip n z) : ‖nullAt ip n z‖ ≤ 5/4 := by
  have hv := hist_mem.mp (domain_hist h.domain)
  change ‖z.v‖ < ip.rp.fc.fb.gp.R_g at hv
  change ‖deriv (fun a => graphU p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a z.v) (meanAt ip n z)‖ ≤ 5/4
  exact norm_deriv_graphU_a_le' ip.rp.fc.fb.hL ip.rp.fc.fb.gp n (meanAt ip n z)
    (v := z.v) hv

lemma smooth_null (h : Setup ip B m E b θ I) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B, Sob p j (nullAt ip n (contact p n m x)) K := by
  induction j with
  | zero => exact ⟨5/4,by norm_num,fun n _ hx => sob_zero.mpr (tangents h n hx).size⟩
  | succ j ih =>
    obtain ⟨A,hA,hb⟩ := h.shapes j
    obtain ⟨K,hK,hf⟩ := ih
    obtain ⟨L,hl,hd⟩ := linear_reactions h.W.region j hA.le
    refine ⟨K+L*K,by positivity,?_⟩
    intro n x hx
    have ht := tangents h n hx
    have he := contact_equilibrium (input_red h.H n hx)
    have hh := hf n x hx
    have hg := hd n ht.safe (he.range h.W.region) (hb n x hx) hh
    exact (lap_gain ht.null hh hg.fast).drop (by omega)

lemma smooth_slope (h : Setup ip B m E b θ I) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B, let z := contact p n m x
      Sob p j (fderiv ℝ (fun u => G p 0 0 u z.v) (shapeAt ip n z) (nullAt ip n z)) K ∧
      Sob p j (slopeAt ip n z) K := by
  obtain ⟨A,hA,hb⟩ := h.shapes j
  obtain ⟨K,hK,hf⟩ := smooth_null h j
  obtain ⟨L,hl,hd⟩ := linear_reactions h.W.region j hA.le
  refine ⟨L*K,by positivity,?_⟩
  intro n x hx z
  have ht := tangents h n hx
  have he := contact_equilibrium (input_red h.H n hx)
  have hg := fun i => (hd i ht.safe (he.range h.W.region) (hb n x hx) (hf n x hx)).slow
  rw [ht.slope]
  exact ⟨hg 0,hg n⟩

end FoldExit.CoeffError
