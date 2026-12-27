module

public import Solution.Injection.PeelInitial

@[expose] public section

/-! # Two PDE runs in a common stable portion of the strip -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}

structure Motion (h : Setup ip B m E b θ I) (x y : Input) (ε T : ℝ) : Prop where
  base : x ∈ ball p B
  perturbed : y ∈ ball p B
  localBase : tiny p B.b b x
  localPerturbed : tiny p B.b b y
  param : ε ∈ Ioo 0 E
  small : ε < h.d₀
  unit : ε ≤ 1
  time : 0 ≤ T
  width : ε*T ≤ θ

abbrev du (m : Family) (x y : Input) (ε : ℝ) := errU 0 (m.run 0 ε x) (m.run 0 ε y)
abbrev dv (m : Family) (x y : Input) (ε : ℝ) := errV 0 (m.run 0 ε x) (m.run 0 ε y)
abbrev df (p : Model) (m : Family) (x y : Input) (ε : ℝ) :=
  driftU p 0 ε (m.run 0 ε x) (m.run 0 ε y)
abbrev dg (p : Model) (m : Family) (x y : Input) (ε : ℝ) :=
  driftV p 0 ε (m.run 0 ε x) (m.run 0 ε y)

lemma Motion.pair (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    LocalPair p B.b h.R ip.R_inc h.A ε t (dampingTolerance p B.b) (rules p B.b I h.c h.d)
      (m.run 0 ε x) (m.run 0 ε y) :=
  h.W.pairs 0 x H.base (tiny_mono H.localBase h.shrink)
    0 y H.perturbed (tiny_mono H.localPerturbed h.shrink) ε H.param H.small t ht.1
      ((mul_le_mul_of_nonneg_left ht.2 H.param.1.le).trans (H.width.trans h.width.window))

lemma Motion.matrix (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    LinearBounds p (p.h-1) ε t (dissipation p B.b) h.L (I.feedback ε) (m.run 0 ε x) (m.run 0 ε y) :=
  (h.W.bound.at_pair h.W.small (h.W.small.trans h.W.cover) (H.pair ht).data
    (H.pair ht).scalar).linear H.param.1.le (H.pair ht)

lemma Motion.live (H : Motion h x y ε T) :
    T ≤ (m.run 0 ε x).t ∧ T ≤ (m.run 0 ε y).t :=
  le_min_iff.mp (H.pair (right_mem_Icc.mpr H.time)).live

def initialU (p : Model) (x y : Input) := down p y.1 - down p x.1
def initialV (p : Model) (x y : Input) := down p y.2 - down p x.2
def restU (p : Model) (m : Family) (x y : Input) (ε : ℝ) :=
  residual p 1 (initialU p x y) (du m x y ε)
def restV (p : Model) (m : Family) (x y : Input) (ε : ℝ) :=
  residual p ε (initialV p x y) (dv m x y ε)

lemma Motion.free (H : Motion h x y ε T) :
    mild p 0 1 0 (Icc 0 T) 0 (df p m x y ε) (restU p m x y ε) ∧
    mild p 0 ε 0 (Icc 0 T) 0 (fun t => ε • dg p m x y ε t) (restV p m x y ε) ∧
    ContinuousOn (df p m x y ε) (Icc 0 T) := by
  have hr := h.H.entry 0 x H.base ε H.param
  have hr' := h.H.entry 0 y H.perturbed ε H.param
  obtain ⟨hx,hy⟩ := H.live
  obtain ⟨hu,hv⟩ := hr.stopped.mild hx
  obtain ⟨hu',hv'⟩ := hr'.stopped.mild hy
  simp only [proj_zero] at hu hv hu' hv'
  refine ⟨?_,?_,?_⟩
  · unfold restU du df errU driftU initialU
    simpa only [proj_zero] using remove_initial zero_le_one hu' hu
  · unfold restV dv dg errV driftV initialV
    simpa only [proj_zero,smul_sub] using
      remove_initial H.param.1.le hv' hv
  unfold df driftU
  simpa only [proj_zero,Pi.sub_def] using
    ((continuous_source hr').1.mono (Icc_subset_Icc_right hy)).sub
      ((continuous_source hr).1.mono (Icc_subset_Icc_right hx))

end FoldExit.Injection
