module

public import Solution.CoeffError.ExitPairs

@[expose] public section

/-! # Low order coefficient comparison with a variable entrance tail constant -/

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
variable {h : Setup ip B m E b θ I}

def lowEstimate (p : Model) (B : Box) (m : Family) (E b : ℝ) (I : Leakage.Branch)
    (l : ℕ) (A : Airy) (K : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Leakage.Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, LocalFlow.tiny p B.b b x → ∀ f,
      leading (terms p n B m A f x) (terms p 0 B m A f x) ≤ K*amplitude p n l 0 I C

theorem low_order (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (l : ℕ) (A : Airy) :
    ∃ K > (0:ℝ), lowEstimate p B m E b I l A K := by
  obtain ⟨C,hc,h₁⟩ := sample_distance (sample_base h l)
  obtain ⟨D,hd,h₂⟩ := sample_distance (sample_second h hu l A)
  obtain ⟨K,hk,h₃⟩ := sample_distance (sample_log h hu H l)
  refine ⟨C+D+K,by positivity,?_⟩
  intro U n T hn ht hb x hx he f
  let i : Sample h l := ⟨n,x,U,T,hn,ht,hb,hx,he⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (h₁ i) (h₂ i)) (h₃ i)

lemma sample_shape (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => shapeAt ip i.n i.z)
      (fun i => shapeAt ip 0 i.z') := by
  obtain ⟨K,hK,hb⟩ := sample_data h l
  refine pair_of ip.hR_inc_pos ?_ hK ?_
  · intro i
    exact ⟨(contact_equilibrium (input_red h.H i.n i.member.2)).fast.le,
      (contact_equilibrium (input_red h.H 0 i.member.2)).fast.le⟩
  exact fun i => (norm_sub_rev _ _).trans_le (hb i).fast.norm

end FoldExit.CoeffError
