module

public import Solution.Accuracy.UniformCriterion
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

public section

/-! # The entrance ball as a Baire space in the prescribed topology -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}

lemma closed (p : Model) (B : Box) : IsClosed (ball p B) := by
  have h₁ : IsClosed {x : Input | avg x.2 = B.b} :=
    isClosed_eq (avgCLM.continuous.comp continuous_snd) continuous_const
  have h₂ : IsClosed {x : Input | ‖x.1-flat (center p B.b)‖ ≤ B.r} :=
    isClosed_le (continuous_fst.sub continuous_const).norm continuous_const
  have h₃ : IsClosed {x : Input | ‖x.2-flat B.b‖ ≤ B.δ} :=
    isClosed_le (continuous_snd.sub continuous_const).norm continuous_const
  exact h₁.inter (h₂.inter h₃)

theorem residual_failure (h : residual p B f τ) :
    ¬ (∀ x ∈ ball p B, Tendsto (fun i => f i x/τ i) atTop (𝓝 0)) := by
  let : CompleteSpace ↥(ball p B) := completeSpace_coe_iff_isComplete.mpr (closed p B).isComplete
  obtain ⟨U,hu,hn,O,hO,hx⟩ := h
  let : Nonempty ↥U := hn.to_subtype
  let : BaireSpace ↥U := hu.baireSpace
  obtain ⟨x,hx'⟩ := (dense_iInter_of_isOpen_nat (fun j => (hO j).1) (fun j => (hO j).2)).nonempty
  intro hc
  obtain ⟨i,hi⟩ := eventually_atTop.1 ((hc _ x.val.property).eventually_le_const zero_lt_one)
  obtain ⟨k,hk,h₁⟩ := hx x (mem_iInter.1 hx') 1 i
  exact h₁.not_ge (hi k hk)

end FoldExit.Accuracy
