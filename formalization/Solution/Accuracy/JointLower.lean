module

public import Solution.Accuracy.TargetCriteria

@[expose] public section

/-! # Extraction of independent thresholds from joint sequences -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}

def pairBound (p : Model) (B : Box) (m : Family) (d n : ℕ) (ε c : ℝ) :=
  separated p n m ε (ball p B) (c * resolution p n d ε)

lemma pairBound.weaken (h : pairBound p B m d n ε C) (he : 0 ≤ ε) (hc : c ≤ C) :
    pairBound p B m d n ε c := by
  obtain ⟨x,hx,y,hy,hd,h'⟩ := h
  exact ⟨x,hx,y,hy,hd,(mul_le_mul_of_nonneg_right hc (resolution_pos p n d he).le).trans h'⟩

theorem joint_lower (hp : localPairs p B m d) :
    ∃ c > (0:ℝ), ∃ N > (0:ℕ), ∃ η > (0:ℝ),
      ∀ n ≥ N, ∀ ε ∈ Ioo 0 η, pairBound p B m d n ε c := by
  by_contra! h
  let a : ℕ → ℝ := fun i => 1 / ((i:ℝ) + 1)
  have ha : ∀ i, 0 < a i := fun i => by dsimp [a]; positivity
  have ha' : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hn e he hf using fun i : ℕ => h (a i) (ha i) (i+1) (Nat.succ_pos i) (a i) (ha i)
  have hn' : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_trans (Nat.le_succ i) (hn i)) tendsto_id
  have he' : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun i => (he i).1)⟩
    exact squeeze_zero (fun i => (he i).1.le) (fun i => (he i).2.le) ha'
  obtain ⟨φ,hφ,U,_,hu,hp'⟩ := hp N e hn' he'
  obtain ⟨x,hx⟩ := hu
  obtain ⟨c,hc,hv⟩ := hp' univ isOpen_univ ⟨⟨x,hx⟩,mem_univ _⟩
  obtain ⟨i,hi,hi'⟩ := (hv.and ((ha'.comp hφ).eventually (gt_mem_nhds hc))).exists
  apply hf (φ i)
  refine pairBound.weaken (C := c) ?_ (he _).1.le (le_of_lt hi')
  obtain ⟨u,hu,v,hv,hd,h'⟩ := hi
  exact ⟨u,inputs_subset _ hu,v,inputs_subset _ hv,hd,h'⟩

/-- Here E is chosen at the maximal radii. Only c and N can depend on the subball. -/
theorem common_lower (hp : localPairs p B m d)
    (h : ∀ η > (0:ℝ), ∃ c > (0:ℝ), ∃ N > (0:ℕ),
      ∀ n ≥ N, ∀ ε ∈ Ico η E, pairBound p B m d n ε c) :
    ∃ c > (0:ℝ), ∃ N > (0:ℕ), ∀ n ≥ N, ∀ ε ∈ Ioo 0 E, pairBound p B m d n ε c := by
  obtain ⟨c,hc,N,hN,η,hη,h₀⟩ := joint_lower hp
  obtain ⟨c',hc',N',_,h₁⟩ := h η hη
  refine ⟨min c c',lt_min hc hc',max N N',hN.trans_le (le_max_left _ _),?_⟩
  intro n hn ε he
  rcases lt_or_ge ε η with hlt | hge
  · exact (h₀ n (le_trans (le_max_left _ _) hn) ε ⟨he.1,hlt⟩).weaken he.1.le (min_le_left _ _)
  exact (h₁ n (le_trans (le_max_right _ _) hn) ε ⟨hge,he.2⟩).weaken he.1.le (min_le_right _ _)

end FoldExit.Accuracy
