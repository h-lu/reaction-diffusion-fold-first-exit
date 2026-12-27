module

public import Solution.Regularity.JetProduct

@[expose] public section

/-! # Composition with a reaction on a fixed compact set -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}

abbrev State := ℝ × ℝ × ℝ

def domain (R : ℝ) := Metric.closedBall (0:State) R
def regularOn (r : Reaction) (R : ℝ) := ∀ z ∈ domain R, ContDiffAt ℝ ∞ r z
def arg (f g : ℝ → ℝ) (e x : ℝ) : State := (f x,g x,e)
def inDomain (f g : ℝ → ℝ) (e R : ℝ) := ∀ x, arg f g e x ∈ domain R
def evaluate (r : Reaction) (f g : ℝ → ℝ) (e x : ℝ) := r (arg f g e x)
def partialR (r : Reaction) (h z : State) := fderiv ℝ r z h

lemma regularOn.partial (h : regularOn r R) (a : State) : regularOn (partialR r a) R :=
  fun z hz => ((h z hz).fderiv_right (by simp : ∞+1 ≤ (∞:WithTop ℕ∞))).clm_apply contDiffAt_const

lemma regularOn.bound (h : regularOn r R) :
    ∃ C ≥ (1:ℝ), ∀ z ∈ domain R, |r z| ≤ C := by
  have hc : ContinuousOn r (domain R) := fun z hz => (h z hz).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨max 1 C,le_max_left _ _,fun z hz => (hC z hz).trans (le_max_right _ _)⟩

lemma regularOn.continuous (h : regularOn r R) (hi : inDomain f g e R)
    (hf : Continuous f) (hg : Continuous g) : Continuous (evaluate r f g e) := by
  have ha : Continuous (arg f g e) := hf.prodMk (hg.prodMk continuous_const)
  exact continuous_iff_continuousAt.mpr fun x => (h _ (hi x)).continuousAt.comp ha.continuousAt

lemma regularOn.chain (h : regularOn r R) (hi : inDomain f g e R)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (evaluate r f g e) ∧ deriv (evaluate r f g e) =
      evaluate (partialR r (1,0,0)) f g e * deriv f + evaluate (partialR r (0,1,0)) f g e * deriv g := by
  have hd (x : ℝ) : HasDerivAt (evaluate r f g e)
      (fderiv ℝ r (arg f g e x) (deriv f x,deriv g x,0)) x :=
    ((h _ (hi x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hf x).hasDerivAt.prodMk ((hg x).hasDerivAt.prodMk (hasDerivAt_const x e)))
  refine ⟨fun x => (hd x).differentiableAt,funext fun x => ?_⟩
  rw [(hd x).deriv,show (deriv f x,deriv g x,(0:ℝ)) =
    deriv f x • ((1,0,0) : State) + deriv g x • ((0,1,0) : State) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (deriv f x),mul_comm (deriv g x)]
  rfl

end FoldExit.Regularity
