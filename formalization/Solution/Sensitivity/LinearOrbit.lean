module

public import Solution.Sensitivity.SquareRootFlow

@[expose] public section

/-! # Superposition of solutions up to the singular time -/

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

structure Generator (T K : ℝ) (G : ℝ → X →L[ℝ] X) : Prop where
  time : T ∈ Ioc 0 1
  cost : 0 ≤ K
  cont : ContinuousOn G (Ico 0 T)
  bound : ∀ t ∈ Ico 0 T, ∀ u : X, ‖G t u‖ ≤ weight K T t * ‖u‖

def Solves (p : Model) (T : ℝ) (G : ℝ → X →L[ℝ] X) (u : X) (U : ℝ → X) :=
  mild p 0 1 0 (Ico 0 T) u (fun t => G t (U t)) U

lemma Generator.solve (g : Generator T K G) (p : Model) (u : X) :
    ∃ U, Solves p T G u U := by
  obtain ⟨U,hU⟩ := variation_open p 0 g.time.1 (proj_zero u) g.cont
    (continuousOn_const (c:=(0:X))) (fun _ _ _ => proj_zero _)
  exact ⟨U,by simpa only [Solves,add_zero] using hU⟩

lemma Solves.control (hu : Solves p T G u U) (g : Generator T K G) :
    Controlled p T K u (fun t => G t (U t)) U :=
  ⟨g.time,g.cost,hu,fun t ht => g.bound t ht _⟩

lemma Solves.limit (hu : Solves p T G u U) (g : Generator T K G) :
    ∃ y, Tendsto (fun r => U (T-r)) (𝓝[>] (0:ℝ)) (𝓝 y) :=
  (hu.control g).limit (g.cont.clm_apply hu.2.1)

lemma Solves.sub (hu : Solves p T G u U) (hv : Solves p T G v V) :
    Solves p T G (u-v) (fun t => U t-V t) := by
  refine ⟨congrArg₂ (·-·) hu.1 hv.1,hu.2.1.sub hv.2.1,?_⟩
  intro t ht
  have he := Incoming.mild_sub (mild_mono hu (initial_segment ht)) (mild_mono hv (initial_segment ht))
  simp only [map_sub]
  exact he.2.2 t (right_mem_Icc.mpr ht.1)

lemma Solves.unique (hu : Solves p T G u U) (hv : Solves p T G u V) (g : Generator T K G)
    (ht : t ∈ Ico 0 T) : U t = V t := by
  have he := ((hu.sub hv).control g).stable ht
  exact sub_eq_zero.mp (by simpa using he)

lemma Solves.smul (hu : Solves p T G u U) (g : Generator T K G) (a : ℝ) :
    Solves p T G (a • u) (fun t => a • U t) := by
  refine ⟨congrArg (a • ·) hu.1,hu.2.1.const_smul a,?_⟩
  intro t ht
  have hc := hu.2.1.mono (initial_segment ht)
  have hg := g.cont.mono (initial_segment ht)
  have he : mild p 0 1 0 (Icc 0 t) (a • U 0) (fun s => G s (a • U s)) (fun s => a • U s) := by
    refine mild_of_hasDerivAt_lap ht.1 (hc.const_smul a) (hg.clm_apply (hc.const_smul a))
      (fun _ _ => proj_zero _) ?_
    intro x hx j
    have hv := (hasDerivAt_coord_mild (mild_mono hu (initial_segment ht))
      (hg.clm_apply hc) hx j).const_mul a
    refine hv.congr_deriv ?_
    simp only [map_smul,Pi.smul_apply,lp.coeFn_smul,smul_eq_mul]
    ring
  rw [hu.1] at he
  exact he.2.2 t (right_mem_Icc.mpr ht.1)

lemma Solves.add (hu : Solves p T G u U) (hv : Solves p T G v V) (g : Generator T K G) :
    Solves p T G (u+v) (fun t => U t+V t) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using hu.sub (hv.smul g (-1))

end FoldExit.Sensitivity
