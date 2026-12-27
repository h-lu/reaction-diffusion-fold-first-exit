module

public import Solution.Packets.PositiveSample

@[expose] public section

/-! # Limits of the quadratic slow impulse on the actual background -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}
open MeasureTheory
variable {G : Chart} {V : ℕ → ℝ → X} {F : ℝ → X}

def impulse (p : Model) (m : Family) (x : Input) (T : ℝ) (n : ℕ) (ε : ℝ) : X :=
  (2:ℕ) • ∫ s in Ici (0:ℝ), weighted p n 1 s (background p m x T n ε s)

theorem singular_impulse (hl : 0 < p.L) (J : Upper.Context h) (ht : T ∈ Ioc 0 J.box.layer.scale.d)
    (hx : (flat a,v) ∈ ball p B) (hs : smooth p v)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0)) (ha : allowed lam)
    (hr : approaches (fun i => e i * μ p (N i)) lam) :
    Tendsto (fun i => impulse p m (flat a,v) T (N i) (e i)) atTop
      (𝓝 (lower p 2 (Sampling.signal hl (m.graph 0) a (down p v) lam))) := by
  refine sample_pulse (V:=fun i => background p m (flat a,v) T (N i) (e i))
    (A:=ip.R_inc) hl (cooling hl h hx) ha hn ?_ (fun _ h' => background_limit J hx hs hn he ht.1 ha hr h')
  filter_upwards [hn.eventually (eventually_gt_atTop 0),he.eventually (Ioo_mem_nhdsGT h.H.hE)]
    with i hN hi
  exact background_control J ht hx hN hi

theorem positive_impulse (hl : 0 < p.L) (J : Upper.Context h) (ht : T ∈ Ioc 0 J.box.layer.scale.d)
    (hx : (flat a,v) ∈ ball p B) (hs : smooth p v)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 t)) (hp : 0 < t)
    (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E) :
    Tendsto (fun i => impulse p m (flat a,v) T (N i) (e i)) atTop
      (𝓝 (lower p 2 (Sampling.signal hl (m.graph 0) a (down p v) none))) := by
  refine sample_pulse (V:=fun i => background p m (flat a,v) T (N i) (e i))
    (A:=ip.R_inc) hl (cooling hl h hx) trivial hn ?_ (fun _ h' => positive_limit J hx hs hn he hp hi ht h')
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hi] with i hN hi'
  exact background_control J ht hx hN hi'

end FoldExit.Packets
