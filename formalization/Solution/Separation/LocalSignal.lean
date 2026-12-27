module

public import Solution.Separation.RelativeRates

@[expose] public section

/-! # Local separation from a nonzero signed time response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Separation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Accuracy
variable {P : Set Input} {V : Set ↥(patch p B P)} {lam : Option ℝ}

def signal (p : Model) (m : Family) (fast : Bool) (d j : ℕ) (x : Input) (α : ℝ)
    (N : ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) :=
  ((actual 0 m (e i) (addPair p fast p.h (N i) j α x)).1 - (actual 0 m (e i) x).1) /
    unitChange p fast d p.h (N i) α (e i)

def responds (p : Model) (m : Family) (fast : Bool) (d j : ℕ) (N : ℕ → ℕ) (e : ℕ → ℝ)
    (x : Input) :=
  ∀ᶠ α in 𝓝[>] (0:ℝ), ∃ t : ℝ, t ≠ 0 ∧ Tendsto (signal p m fast d j x α N e) atTop (𝓝 t)

lemma separation_floor (hl : 0 < p.L) (hn : 0 < n) (he : 0 < ε) (ha : 0 < α)
    (hv : resolution p n d ε ≤ C*factor p fast d n ε) (hC : 0 < C)
    (hc : 0 < c) (hs : c ≤ |s / unitChange p fast d p.h n α ε|) :
    c*α^2/C*resolution p n d ε ≤ |s| := by
  rw [abs_div,abs_of_pos (change_pos hl hn ha he),le_div_iff₀ (change_pos hl hn ha he)] at hs
  refine le_trans (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ c*α^2/C)) ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hC.ne',mul_assoc]
  exact (mul_le_mul_of_nonneg_left (change_floor hl hn he) hc.le).trans hs

lemma local_separation (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hC : 0 < C)
    (hf : ∀ᶠ i in atTop, resolution p (N i) d (e i) ≤ C*factor p fast d (N i) (e i))
    (hp : IsOpen P) (hv : IsOpen V) (hne : V.Nonempty)
    (hr : ∀ x ∈ P, interiorData p B x → finiteInput x → responds p m fast d j N e x) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, separated p (N i) m (e i) (inputs V)
      (c*resolution p (N i) d (e i)) := by
  obtain ⟨x,hx,hi,hu,hx',δ,hδ,hb⟩ := open_test hp hv hne
  have ha : 0 < δ/(2*Real.sqrt (4^p.h)) := by positivity
  obtain ⟨α,⟨ha₁,ha₂⟩,v,hv₀,hv'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and (hr x hx hi hu)).exists
  have ht := half_pos (abs_pos.mpr hv₀)
  have hα : 2*Real.sqrt (4^p.h)*α < δ := (lt_div_iff₀' (by positivity)).mp ha₂
  refine ⟨|v|/2*α^2/C,by positivity,?_⟩
  filter_upwards [hf,hv'.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hv₀))),
    hn.eventually (eventually_gt_atTop 0),hn.eventually (eventually_ge_atTop j),
    (tendsto_nhdsWithin_iff.mp he).2] with i hfi hvi hni hji hei
  obtain ⟨hy,hd⟩ := nearby_pair (x:=x) (fast:=fast) hh hni hji ha₁ hα
  exact ⟨_,hb _ hy ((pair_mean hni).trans hi.1),x,hx',hd,
    separation_floor hl hni hei ha₁ hfi hC ht hvi.le⟩

end FoldExit.Separation
