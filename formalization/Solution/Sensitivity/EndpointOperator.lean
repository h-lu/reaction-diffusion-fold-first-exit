module

public import Solution.Sensitivity.LinearOrbit

@[expose] public section

/-! # The terminal value of a singular linear evolution as a bounded operator -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}

structure Evolution (p : Model) (T K : ℝ) (G : ℝ → X →L[ℝ] X) where
  coeff : Generator T K G
  path : X → ℝ → X
  final : X →L[ℝ] X
  solution : ∀ u, Solves p T G u (path u)
  limit : ∀ u, Tendsto (fun r => path u (T-r)) (𝓝[>] (0:ℝ)) (𝓝 (final u))

lemma end_bound (hu : Solves p T G u U) (g : Generator T K G)
    (he : Tendsto (fun r => U (T-r)) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    ‖v‖ ≤ growth K*‖u‖ := by
  refine le_of_tendsto he.norm ?_
  filter_upwards [Ioo_mem_nhdsGT g.time.1] with r hr
  exact (hu.control g).stable ⟨sub_nonneg.mpr hr.2.le,sub_lt_self _ hr.1⟩

lemma end_unique (hu : Solves p T G u U) (hv : Solves p T G u V) (g : Generator T K G)
    (he : Tendsto (fun r => U (T-r)) (𝓝[>] (0:ℝ)) (𝓝 v))
    (hf : Tendsto (fun r => V (T-r)) (𝓝[>] (0:ℝ)) (𝓝 w)) : v = w := by
  refine tendsto_nhds_unique_of_eventuallyEq he hf ?_
  filter_upwards [Ioo_mem_nhdsGT g.time.1] with r hr
  exact hu.unique hv g ⟨sub_nonneg.mpr hr.2.le,sub_lt_self _ hr.1⟩

theorem evolution_exists (g : Generator T K G) (p : Model) :
    Nonempty (Evolution p T K G) := by
  choose Z hz using g.solve p
  choose F hf using fun u => (hz u).limit g
  have ha (u v : X) : F (u+v) = F u+F v :=
    end_unique (hz (u+v)) ((hz u).add (hz v) g) g (hf _) ((hf u).add (hf v))
  have hs (a : ℝ) (u : X) : F (a • u) = a • F u :=
    end_unique (hz (a • u)) ((hz u).smul g a) g (hf _) ((hf u).const_smul a)
  let L : X →ₗ[ℝ] X := ⟨⟨F,ha⟩,hs⟩
  let A := L.mkContinuous (growth K) (fun u => end_bound (hz u) g (hf u))
  exact ⟨⟨g,Z,A,hz,hf⟩⟩

variable (P : Evolution p T K G)

lemma Evolution.bound (u : X) : ‖P.final u‖ ≤ growth K*‖u‖ :=
  end_bound (P.solution u) P.coeff (P.limit u)

lemma Evolution.stable (u : X) (ht : t ∈ Ico 0 T) :
    ‖P.path u t‖ ≤ growth K*‖u‖ :=
  ((P.solution u).control P.coeff).stable ht

lemma Evolution.tail (u : X) (hs : s ∈ Ico 0 T) :
    ‖P.final u-heat p (T-s) (P.path u s)‖ ≤ 2*Real.sqrt (T-s)*K*growth K*‖u‖ := by
  have ht : Tendsto (fun r => T-r-s) (𝓝[>] (0:ℝ)) (𝓝 (T-s)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=T)).sub
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).sub_const s
  have hh := (continuousOn_heat p (P.path u s)).continuousAt (Ici_mem_nhds (sub_pos.mpr hs.2))
  refine le_of_tendsto ((P.limit u).sub (hh.tendsto.comp ht)).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with r hr
  have hs' : s ≤ T-r := by linarith only [hr.2]
  exact ((P.solution u).control P.coeff).restart
    ⟨hs.1.trans hs',sub_lt_self _ hr.1⟩ ⟨hs.1,hs'⟩

end FoldExit.Sensitivity
