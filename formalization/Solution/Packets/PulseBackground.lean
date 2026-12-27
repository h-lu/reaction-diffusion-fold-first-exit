module

public import Solution.Packets.LayerSampling

@[expose] public section

/-! # Sampling with a fixed cutoff in slow time -/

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

def clock (p : Model) (n : ℕ) (ε s : ℝ) := s / (ε * μ p n)

def background (p : Model) (m : Family) (x : Input) (T : ℝ) (n : ℕ) (ε s : ℝ) :=
  (m.run 0 ε x).u (min (clock p n ε s) (T / ε))

lemma clock_scale (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, 0 < e i) (s : ℝ) :
    Tendsto (fun i => e i * clock p (N i) (e i) s) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => s / μ p (N i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Curvature.frequency_limit hl).comp hn)
  refine ht.congr' ?_
  filter_upwards [he] with i hi
  rw [clock,mul_comm (e i) (μ p (N i)),← div_div,mul_div_cancel₀ _ hi.ne']

lemma clock_pos (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, 0 < e i) (hs : 0 < s) :
    ∀ᶠ i in atTop, 0 < clock p (N i) (e i) s := by
  filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with i hi hn'
  exact div_pos hs (mul_pos hi (mu_pos hl hn'))

lemma before_cut (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, 0 < e i) (ht : 0 < T) (s : ℝ) :
    ∀ᶠ i in atTop, clock p (N i) (e i) s ≤ T / e i := by
  filter_upwards [he,(clock_scale hl hn he s).eventually (gt_mem_nhds ht)] with i hi h'
  exact (le_div_iff₀' hi).mpr (le_of_lt h')

lemma background_limit (J : Upper.Context h) (hx : (flat a,v) ∈ ball p B) (hs : smooth p v)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0)) (ht : 0 < T)
    (ha : allowed lam) (hr : approaches (fun i => e i * μ p (N i)) lam) (hs' : 0 < s) :
    Tendsto (fun i => background p m (flat a,v) T (N i) (e i) s) atTop
      (𝓝 (observed p (m.graph 0) (down p v) a lam s)) := by
  have hl := ip.rp.fc.fb.hL
  have hc := cooling hl h hx
  have hv := (tendsto_nhdsWithin_iff.mp he).2
  have hf := hc.observed_limit (ws:=fun _ => down p v) (Eventually.of_forall fun _ => hc)
    tendsto_const_nhds h.H.hb.1 (positive_rates hl hn he) hr ha hs'
  refine (sample_fast J hx hs he (clock_pos hl hn hv hs') (clock_scale hl hn hv s) hf).congr' ?_
  filter_upwards [before_cut hl hn hv ht s] with i hi
  rw [background,min_eq_left hi]

end FoldExit.Packets
