module

public import Solution.Accuracy.TailFailure

@[expose] public section

/-! # Local pairs of indistinguishable inputs and the exit-time criterion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {U : Set ↥(ball p B)} {V : Set ↥U} {κ : ℕ → ℕ}

def inputs (V : Set ↥U) := (fun x : U => x.val.val) '' V

lemma inputs_subset (V : Set ↥U) : inputs V ⊆ ball p B := by
  rintro _ ⟨x,_,rfl⟩
  exact x.val.property

/-- Along a joint limit one may further restrict the sequence. The relative open set
is chosen before its subregions and the separation constant may depend on them. -/
def localPairs (p : Model) (B : Box) (m : Family) (d : ℕ) :=
  ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    ∃ U : Set ↥(ball p B), IsOpen U ∧ U.Nonempty ∧
      ∀ V : Set ↥U, IsOpen V → V.Nonempty → ∃ c > (0:ℝ), ∀ᶠ i in atTop,
        separated p (N (φ i)) m (e (φ i)) (inputs V) (c*resolution p (N (φ i)) d (e (φ i)))

def continuousClock (p : Model) (B : Box) (m : Family) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), riseWindow p B m ε ∧
    ∀ n, ContinuousOn (discrepancy p n m .time ε) (ball p B)

theorem time_failure (hL : 0 < p.L) (hu : realizes p B m E) (hc : continuousClock p B m)
    (hp : localPairs p B m d) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hb : ¬ boundedRatio (fun i => resolution p (N i) d (e i)) τ) :
    residual p B (fun i => discrepancy p (N i) m .time (e i)) τ := by
  obtain ⟨κ,hκ,hg⟩ := unbounded hτ hb
  obtain ⟨φ,hφ,U,ho,hu',h⟩ := hp _ _ (hn.comp hκ) (he.comp hκ)
  have hκ' := hκ.comp hφ
  have hd : dominates (fun i => resolution p (N i) d (e i)) τ (κ ∘ φ) :=
    fun M => hφ.eventually (hg M)
  refine residual_of_exceeds ho hu' hτ ?_ (exceeds_of_local hκ' hd ?_)
  · exact (he.eventually hc).mono fun _ hi => hi.2 _
  intro V hv hne
  obtain ⟨c,hc,h⟩ := h V hv hne
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [h,(he.comp hκ').eventually (Ioo_mem_nhdsGT hu.1)] with i hi ht
  obtain ⟨_,⟨x,hx,rfl⟩,h'⟩ := hi.time hL hu ht (inputs_subset V)
  exact ⟨x,hx,by rw [div_mul_eq_mul_div]; exact h'⟩

end FoldExit.Accuracy
