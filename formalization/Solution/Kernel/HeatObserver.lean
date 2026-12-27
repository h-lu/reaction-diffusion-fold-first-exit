module

public import Solution.Kernel.Runout

@[expose] public section

/-! # Propagation of a time-dependent observation by slow heat -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

def received (p : Model) (B : ℝ → X →L[ℝ] X) (ε T t : ℝ) :=
  (propagate p (ε*(T-t))).comp (B t)

lemma Observer.received (hb : Observer K B) (p : Model) (ε T : ℝ) :
    Observer K (Kernel.received p B ε T) := by
  refine ⟨hb.nonneg,?_,fun t u => ?_⟩
  · have hc : Continuous (fun z : ℝ × X => ε*(T-z.1)) := by fun_prop
    simpa only [Function.comp_def,Kernel.received,ContinuousLinearMap.comp_apply]
      using (propagate_cont p).comp (hc.prodMk hb.cont)
  simp only [Kernel.received,ContinuousLinearMap.comp_apply,propagate,heatCLM_eq_heat]
  exact (norm_heat_le p (le_max_right _ _) _).trans (hb.bound t u)

lemma Observer.after (hb : Observer K B) (L : X →L[ℝ] X) :
    Observer (‖L‖*K) (fun r => L.comp (B r)) :=
  ⟨mul_nonneg (norm_nonneg _) hb.nonneg,L.continuous.comp hb.cont,fun t u =>
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb.bound t u)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩

lemma future_after (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (L : X →L[ℝ] X) (v : X) :
    future p A (fun r => L.comp (B r)) v = L (future p A B v) :=
  L.integral_comp_comm (future_integrable ha hb p v)

lemma received_limit (H : Scaling e l) (hs : 0 < s) (p : Model)
    (ht : Tests (fun i t => β i (r/l i+t)) B) :
    Tests (fun i t => received p (β i) (e i) (s/e i) (r/l i+t))
      (fun t => (heatCLM p s hs.le).comp (B t)) := by
  intro t ht' u ξ hξ
  have hu := ht t ht' u ξ hξ
  have hz := propagate_limit (ξ:=fun i => β i (r/l i+t) (ξ i)) (u:=B t u)
    p hs.le (H.lag s r t) hu
  simpa only [received,ContinuousLinearMap.comp_apply] using hz

end FoldExit.Kernel
