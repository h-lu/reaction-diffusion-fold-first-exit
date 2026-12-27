module

public import Solution.Inner.UniformDrift

@[expose] public section

/-! # A single stable integral independent of the physical parameter -/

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

def terminalResponse (Z : ℝ → ℝ → X) := ∫ s in Iic (0:ℝ), Z s 0

structure DriftResponse (fc : FoldChartParams p) (n : ℕ) (z : Contact) (B : Box)
    (o : ℝ → ℝ) (Z : ℝ → ℝ → X) (d : ℝ) : Prop where
  orbit : Orbit p n (buildChart fc n) z B o
  path : SectionPath fc n z B
  forces : ∀ s ≤ 0, ‖sectionForce p n (buildChart fc n) z o s‖ ≤ d
  evolution : ∀ s ≤ 0, Evolves p n (sectionLinear fc n z o) s
      (sectionForce p n (buildChart fc n) z o s) (Z s)
  integral : IntegrableOn (fun s => Z s 0) (Iic 0)
  bound : ‖terminalResponse Z‖ ≤ (μ p 1/2)⁻¹*d

lemma DriftResponse.flow (h : DriftResponse fc n z B o Z d) :
    StableFlow p n (sectionLinear fc n z o) := h.path.flow h.orbit.continuous h.orbit.maps

lemma DriftResponse.source (h : DriftResponse fc n z B o Z d) (hs : s ≤ 0) :
    avg (sectionForce p n (buildChart fc n) z o s) = 0 :=
  (h.path.drift_space (h.orbit.maps hs)).2

lemma DriftResponse.correction (h : DriftResponse fc n z B o Z d) (v : X) :
    let g := buildChart fc n
    fastCorrection p n g z B v (sectionD g z B v+terminalResponse Z) :=
  ⟨o,h.orbit.final,h.orbit.limit,h.orbit.dynamics,Z,
    fun s hs => ⟨h.evolution s hs,fun _ ht =>
      h.flow.average (h.source hs) (h.evolution s hs) ht⟩,h.integral,rfl⟩

theorem Flight.response (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hs : simple p n (buildChart ip.rp.fc n) z B c) :
    ∃ o Z, DriftResponse ip.rp.fc n z B o Z (driftBound A U M) := by
  let g := buildChart ip.rp.fc n
  obtain ⟨o,h₁,h₂,h₃⟩ := section_orbit ip.rp.fc.fb.hL h.chart h.red.red hs
  have ho : Orbit p n g z B o := ⟨h₁,h₂,h₃⟩
  have hp := section_path h.chart h.red.red
  have hl := hp.flow ho.continuous ho.maps
  have hf := h.force_bound ho
  obtain ⟨Z,hZ,hi,hb⟩ := hl.integral (f := sectionForce p n g z o)
    (hp.regular.2.comp ho.continuous ho.maps) (fun _ hs => (hp.drift_space (ho.maps hs)).1)
    (fun _ hs => (hp.drift_space (ho.maps hs)).2) hf
  exact ⟨o,Z,ho,hp,hf,fun s hs => (hZ s hs).1,hi,hb⟩

end FoldExit.Inner
