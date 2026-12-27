module

public import Solution.Upper.CommonBox
public import Solution.Accuracy.TimeContinuous
public import Solution.Wave.PositiveInterval

@[expose] public section

/-! # One parameter threshold before shrinking the two input radii -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.AiryAsymp
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

lemma restrict_expansion (ht : expansion p B m A₀ f E) (he : E' ≤ E) :
    expansion p B m A₀ f E' := by
  obtain ⟨s,hs,C,hC,hf⟩ := ht
  refine ⟨s,hs,C,hC,?_⟩
  intro n x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf n x hx
  exact ⟨h₀,h₁,h₂,h₃,fun e hu => h₄ e ⟨hu.1,hu.2.trans_le he⟩⟩

lemma restrict_realizes (ht : realizes p B m E) (he : E' ∈ Ioc 0 E) :
    realizes p B m E' := by
  obtain ⟨_,s,hs,c,hc,hf⟩ := ht
  refine ⟨he.1,s,hs,c,hc,?_⟩
  intro n
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hf n
  exact ⟨h₀,h₁,h₂,fun x hx e hu => h₃ x hx e ⟨hu.1,hu.2.trans_le he.2⟩⟩

structure FiniteWindow (h : Setup ip B m E b θ I) (d : ℕ) (E' C : ℝ) (N : ℕ)
    (f : ℕ → Input → Exit) : Prop where
  cut : E' ∈ Ioc 0 E
  pos : 0 < C
  first : 0 < N
  family : ∀ r ≤ B.r, ∀ δ ≤ B.δ, let D : Box := ⟨B.b,B.ρ,r,δ⟩
    realizes p D m E' ∧ expansion p D m standardAiry f E'
  rise : ∀ e ∈ Ioo 0 E', Observation.riseWindow p B m e
  rates : ∀ e ∈ Ioo 0 E', ∀ n ≥ N,
    ∀ x ∈ ball p ⟨B.b,B.ρ,min B.r b,min B.δ b⟩, Estimates p m n d e x true C

theorem Context.finite (F : Context h) (hi : I.idx = some d) :
    ∃ E' C N f, FiniteWindow h d E' C N f := by
  obtain ⟨a,ha,f,_,hu⟩ := F.box.full h.hh F.space F.op
  obtain ⟨C,hC,N,hN,hb⟩ := uniform_upper h F.box F.space F.op hi le_rfl le_rfl
  obtain ⟨s,hs,hg⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ha.1).mp
    (hb.and (Observation.physical_rise F.box h.hh F.space F.op))
  have hp : min a s ∈ Ioc 0 a := ⟨lt_min ha.1 hs,min_le_left _ _⟩
  refine ⟨min a s,C,N,f,⟨hp.1,hp.2.trans ha.2⟩,hC,hN,?_,?_,?_⟩
  · intro r hr δ hd
    obtain ⟨ht,_,_,hx⟩ := hu r hr δ hd
    exact ⟨restrict_realizes ht hp,restrict_expansion hx hp.2⟩
  · exact fun _ he => (hg ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).2
  exact fun _ he => (hg ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).1

end FoldExit.Upper
