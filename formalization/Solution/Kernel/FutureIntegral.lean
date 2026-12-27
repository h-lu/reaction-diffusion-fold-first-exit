module

public import Solution.Kernel.FlowResponse

@[expose] public section

/-! # A bounded observation of the fast field over its future evolution -/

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

structure Observer (K : ℝ) (B : ℝ → X →L[ℝ] X) : Prop where
  nonneg : 0 ≤ K
  cont : Continuous (fun z : ℝ × X => B z.1 z.2)
  bound : ∀ t u, ‖B t u‖ ≤ K*‖u‖

lemma Observer.apply {Y : Type} [TopologicalSpace Y] (hb : Observer K B)
    {r : Y → ℝ} {w : Y → X} (hr : Continuous r) (hw : Continuous w) :
    Continuous (fun y => B (r y) (w y)) :=
  hb.cont.comp (hr.prodMk hw)

lemma Observer.shift (hb : Observer K B) (s : ℝ) : Observer K (fun t => B (s+t)) :=
  ⟨hb.nonneg,hb.apply (continuous_const.add continuous_fst) continuous_snd,fun _ => hb.bound _⟩

lemma Observer.cumulative (hb : Observer K B) (ha : Stable γ A) (p : Model)
    (hf : Continuous f) (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, B t (impulseFlow p A f t)) = ∫ s in (0:ℝ)..T, injected p A B s T (f s) := by
  let F := fun s t => B t (applyAt p A s t (f s))
  have hc : Continuous (Function.uncurry F) := hb.apply continuous_snd
    (ha.continuous_applyAt p continuous_fst continuous_snd (hf.comp continuous_fst))
  refine Eq.trans ?_ (triangle_swap hT hc.continuousOn).symm
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  exact ha.distribute p hf ht.1 _

def future (p : Model) (A B : ℝ → X →L[ℝ] X) (v : X) :=
  ∫ t in Ioi (0:ℝ), B t (evolution p A v t)

def partialFuture (p : Model) (A B : ℝ → X →L[ℝ] X) (v : X) (T : ℝ) :=
  (Iic T).indicator (fun t => B t (evolution p A v t))

lemma partial_eq (p : Model) (A B : ℝ → X →L[ℝ] X) (u : X) (ht : s ≤ T) :
    injected p A B s T u =
      ∫ t in Ioi (0:ℝ), partialFuture p (fun r => A (s+r)) (fun r => B (s+r)) u (T-s) t := by
  rw [injected,partialFuture,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht)]
  have hi := intervalIntegral.integral_comp_add_left (fun r => B r (applyAt p A s r u))
    s (a:=0) (b:=T-s)
  rw [add_zero,add_sub_cancel] at hi
  simpa only [applyAt,add_sub_cancel_left] using hi.symm

end FoldExit.Kernel
