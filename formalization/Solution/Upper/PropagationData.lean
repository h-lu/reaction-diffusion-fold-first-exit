module

public import Solution.Alignment.UniformPropagation
public import Solution.CoeffError.LeadingRates
public import Solution.Recovery.EntranceSync

@[expose] public section

/-! # Rank and parameter quantifiers for the upper bounds -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

structure Valid (h : Setup ip B m E b θ I) (l : ℕ) (e K : ℝ) : Prop where
  param : e ∈ Ioo 0 E
  before : e < h.d₀
  unit : e ≤ 1
  bound : ∀ {σ} (P : Paths h l e σ),
    size (actual P.n m e P.x-actual 0 m e P.x) ≤ K*σ ∧
    history P P.stop (K*min 1 (σ/e))

theorem valid_eventually (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), Valid h l e K := by
  obtain ⟨K,hK,hb⟩ := Alignment.propagation h Q G₀ H l
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT h.W.pos,Ioo_mem_nhdsGT one_pos]
    with e he hu ht hc
  exact ⟨hu,ht.2,hc.2.le,he⟩

def Valid.paths (v : Valid h l e K) (hn : Leakage.Large p n) (hc : 0 ≤ C)
    (ht : tailEstimate p B m E U (p.h-1) 2 n C) (hx : x ∈ U ∩ ball p B)
    (hy : LocalFlow.tiny p B.b b x) (hs : amplitude p n l e I C ≤ σ) :
    Paths h l e σ :=
  ⟨⟨n,x,U,C,hn,hc,ht,hx,hy⟩,v.param,v.before,v.unit,hs⟩

lemma subdata (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (hx : x ∈ ball p ⟨B.b,B.ρ,r,δ⟩) : x ∈ ball p B ∧ LocalFlow.tiny p B.b b x :=
  ⟨subball (le_min_iff.mp hr).1 (le_min_iff.mp hd).1 hx,
    hx.2.1.trans (le_min_iff.mp hr).2,hx.2.2.trans (le_min_iff.mp hd).2⟩

lemma spatial_le (p : Model) (j : ℕ) (w : X) : spatial p j w ≤ ‖w‖ := by
  by_cases hj : j = 0
  · subst j; exact energy_le p w
  simp [spatial,hj]

lemma sync_path (P : Paths h l e σ) (hi : I.idx = some d) (hj : j ≤ 1)
    (ht : history P P.stop A) (h₀ : syncCost (LocalFlow.dissipation p B.b) h.L*P.C*tail p P.n j ≤ R)
    (h₁ : 2*A ≤ R) : sync p P.n m j e P.x ≤ R := by
  have hs : 0 ≤ P.stop := le_min P.first.stopped.pos.le P.second.stopped.pos.le
  apply csSup_le ((nonempty_Icc.mpr hs).image _)
  rintro _ ⟨t,htt,rfl⟩
  rcases le_total t (θ/e) with ht'|ht'
  · exact (entrance_sync h.W h.H h.hh hi h.width P.nn P.tail P.member P.close P.param
      P.before P.unit hj ⟨htt.1,ht'⟩).trans h₀
  have hu := (ht.shrink htt.2).now ht'
  exact ((add_le_add ((spatial_le p j _).trans hu.1)
    ((spatial_le p j _).trans hu.2)).trans_eq (two_mul A).symm).trans h₁

end FoldExit.Upper
