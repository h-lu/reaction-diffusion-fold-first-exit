module

public import Solution.Probe.ProbeCriteria

@[expose] public section

/-! # The linearized fast propagator at arbitrary starting times -/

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

def path (p : Model) (A : ℝ → X →L[ℝ] X) (u : X) (T : ℝ) (U : ℝ → X) :=
  mild p 0 1 0 (Icc 0 T) u (fun t => A t (U t)) U

lemma path_exists (p : Model) (hA : Continuous A) (u : X) (hT : 0 ≤ T) :
    ∃ U, path p A u T U := by
  obtain ⟨U,hU⟩ := variation_compact p 0 hT (proj_zero u) hA.continuousOn
    (b:=fun _ => 0) continuousOn_const (fun _ _ _ => proj_zero _)
  exact ⟨U,by simpa only [path,add_zero] using hU⟩

lemma path.agree (hU : path p A u T U) (hV : path p A u T V) (hA : Continuous A)
    (ht : 0 ≤ T) : EqOn U V (Icc 0 T) :=
  variation_unique (b:=fun _ => 0) ht hA.continuousOn
    (by simpa only [add_zero,path] using hU) (by simpa only [add_zero,path] using hV)

open Classical in
def evolution (p : Model) (A : ℝ → X →L[ℝ] X) (u : X) (t : ℝ) : X :=
  if hA : Continuous A then
    (path_exists p hA u (le_max_right t 0)).choose (max t 0)
  else 0

lemma evolution_spec (p : Model) (hA : Continuous A) (u : X) (hT : 0 ≤ T) :
    path p A u T (evolution p A u) := by
  obtain ⟨U,hU⟩ := path_exists p hA u hT
  have he : EqOn (evolution p A u) U (Icc 0 T) := by
    intro t ht
    rw [evolution,dite_eq_left hA]
    have hk := (max_le ht.2 hT)
    have hg := (path_exists p hA u (le_max_right t 0)).choose_spec
    exact (hg.agree (mild_mono hU (Icc_subset_Icc_right hk)) hA
      (le_max_right _ _) (right_mem_Icc.mpr (le_max_right _ _))).trans
      (congrArg U (max_eq_left ht.1))
  refine ⟨(he (left_mem_Icc.mpr hT)).trans hU.1,hU.2.1.congr he,?_⟩
  intro t ht
  obtain ⟨_,hi,hq⟩ := hU.2.2 t ht
  have hh : ∀ r ∈ Ioc 0 t, heat p (1*(t-r)) (A r (U r)) =
      heat p (1*(t-r)) (A r (evolution p A u r)) := by
    intro r hr
    rw [he ⟨hr.1.le,hr.2.trans ht.2⟩]
  refine ⟨proj_zero _,?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
    exact hi.congr_fun hh measurableSet_Ioc
  rw [he ht,hq]
  congr 1
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
    rw [uIoc_of_le ht.1] at hr
    exact hh r hr)

end FoldExit.Kernel
