module

public import Solution.Profiles.StationaryUniqueness

@[expose] public section

/-! # Identifying the prescribed profile with the actual lower equilibrium -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}

lemma in_plane (hl : 0 < p.L) {Q : Plane → Prop} {ls : ι → Input}
    (hs : Tendsto ls l (𝓝 0)) (hq : ∀ᶠ x in 𝓝 (0:Plane), Q x) :
    ∀ᶠ i in l, ∀ t ∈ domK p, Q (value p (ls i).1 t,value p (ls i).2 t) := by
  have hh : Entry.point p 0 = 0 := Prod.ext (origin_center p) rfl
  rw [← hh] at hq
  obtain ⟨a,ha,he⟩ := scalar_radius hl hq
  filter_upwards [hs.eventually (Metric.ball_mem_nhds _ ha)] with i hi t ht
  rw [dist_zero_right,Prod.norm_def,max_lt_iff] at hi
  have hm : nearCenter p 0 0 (ls i).1 (ls i).2 a := by
    constructor
    · simpa only [origin_center,flat_zero,sub_zero,sob_zero] using hi.1.le
    · simpa only [flat_zero,sub_zero,sob_zero] using hi.2.le
  simpa only [mix,sub_zero,one_smul,zero_smul,add_zero] using
    he hm hm 0 (left_mem_Icc.mpr zero_le_one) t ht

variable {R : SlowValue p B} (P : Compensation R x y)

def Compensation.fast (s : ℝ) := flat (center p B.b) + (P.data s).1

lemma Compensation.fast_limit : Tendsto P.fast (𝓝 0) (𝓝 (flat (center p B.b))) := by
  have ht := (P.tends.fst_nhds).const_add (flat (center p B.b))
  rw [Prod.fst_zero,add_zero] at ht
  exact ht

lemma Compensation.pointwise (hl : 0 < p.L) (hh : 1 ≤ p.h) (hx : shape p x) (hy : shape p y) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ domK p,
      let z : Plane := (value p (P.data s).1 t,value p (P.data s).2 t)
      value p (down p (P.entry s)) t = B.b + R.shift z ∧
      p.f (value p (P.fast s) t,value p (down p (P.entry s)) t,0) = z.2 := by
  obtain ⟨L₀⟩ := local_of_near p R.smooth
  filter_upwards [P.low hl hh hx hy,P.tends.eventually L₀.near,in_plane hl P.tends R.equation]
    with s hs hr he t ht
  dsimp only
  rw [hs,fast,value_add hl,value_add hl,Spectral.value_flat,Spectral.value_flat,
    offset,applyLaw,react_value hl L₀.reg hr ht]
  exact ⟨rfl,he t ht⟩

lemma Compensation.stationary (J : Upper.Context h) (W : Sensitivity.Domain ip B m)
    (hx : shape p x) (hy : shape p y) :
    ∀ᶠ s in 𝓝 (0:ℝ), (m.graph 0).lower (down p (P.entry s)) = P.fast s := by
  have hl := ip.rp.fc.fb.hL
  obtain ⟨a,ha,hu⟩ := local_unique J
  have hn := P.near hl h.hh hx hy
  have hv := Density.down_limit h.hh hn
  have hw := (Memory.lower_at_flat J.box.layer).1.tendsto.comp hv
  rw [(Memory.lower_at_flat J.box.layer).2] at hw
  filter_upwards [hn.eventually (nearby J one_pos),P.pointwise hl h.hh hx hy,
    P.fast_limit.norm.eventually_le_const (center_inside h W),
    small_fields (p:=p) (B:=B) P.fast_limit hv ha,small_fields (p:=p) (B:=B) hw hv ha] with s hs he hb hh ht
  have hr := Background.data (x:=constantFast p B (P.entry s)) h hs.1
  let v := down p (P.entry s)
  have h₁ : Range p h.R ip.R_inc 0 (P.fast s) v :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hb,hr.size.le⟩
  have h₂ : Range p h.R ip.R_inc 0 ((m.graph 0).lower v) v :=
    ⟨h.W.region.cover,h₁.small,hr.stationary,hr.size.le⟩
  refine hu (u:=P.fast s) (v:=v) (u':=(m.graph 0).lower v) h₁ h₂ hh ht ?_
    (rest_lap (x:=constantFast p B (P.entry s)) h hs.1)
  have hf : react p p.f 0 (P.fast s) v = (P.data s).2 := by
    apply values_ext hl
    intro t hc
    rw [react_value hl h.W.region.fast h₁ hc]
    exact (he t hc).2
  rw [hf]
  exact P.lap hx hy s

end FoldExit.Profiles
