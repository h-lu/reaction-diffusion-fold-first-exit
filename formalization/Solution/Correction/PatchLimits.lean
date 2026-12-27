module

public import Solution.Correction.StablePatch

@[expose] public section

/-! # Locality at the frozen time scale and on the reduced interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}

lemma Zone.limit {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → X}
    (hu : Tendsto f l (𝓝 u)) (hv : Tendsto g l (𝓝 v))
    (hz : ∀ᶠ i in l, Zone h δ (f i) (g i)) : Zone h δ u v :=
  ⟨⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,
    le_of_tendsto hu.norm (hz.mono fun _ hi => hi.range.fast),
    le_of_tendsto hv.norm (hz.mono fun _ hi => hi.range.slow)⟩,
    sob_limit (hu.sub_const _) tendsto_const_nhds (hz.mono fun _ hi => hi.near.fast),
    sob_limit (hv.sub_const _) tendsto_const_nhds (hz.mono fun _ hi => hi.near.slow)⟩

abbrev frozenAt (p : Model) (m : Family) (n : ℕ) (x : Input) (Z : ℝ → X) :=
  frozen p n (m.graph n) (down p x.1) (down p x.2) Z
abbrev datum (p : Model) (n : ℕ) (x : Input) := proj n (down p x.2)
abbrev equilibrium (p : Model) (m : Family) (n : ℕ) (x : Input) :=
  (m.graph n).lower (datum p n x)

lemma Patch.live (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) (hy : tiny p B.b H.d x)
    (he : s ∈ Ioo 0 E) (hs : s < H.d) (ht : 0 ≤ t) (hd : s*t ≤ H.d) :
    Zone h H.δ ((m.run n s x).u t) ((m.run n s x).v t) := by
  obtain ⟨hl,hn⟩ := H.localData n x hx hy s he hs t ht hd
  have hw := (h.H.entry n x hx s he).small_fields t ⟨ht,hl⟩
  exact ⟨⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hw.1.le,hw.2.le⟩,hn⟩

lemma Patch.frozen_zone (H : Patch h) (hx : x ∈ ball p B) (hy : tiny p B.b H.d x)
    (hz : frozenAt p m n x Z) (ht : 0 ≤ t) :
    Zone h H.δ (Z t) (datum p n x) := by
  obtain ⟨Z',hz',_,_,hu⟩ := h.H.frozen_memory n hx
  rw [frozen_unique ip.rp.fc.fb.hL hz hz' t ht]
  have hm := right_mem_Icc.mpr ht
  refine Zone.limit ((hu t ht).tendsto_at hm)
    (((h.H.freeze n hx).slow t ht).tendsto_at hm) ?_
  have hv := zero_time.mul_const t
  rw [zero_mul] at hv
  filter_upwards [Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT H.pos,
    hv.eventually_lt_const H.pos] with e he hs h₁
  exact H.live n hx hy he hs.2 ht h₁.le

lemma Patch.static_zone (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) (hy : tiny p B.b H.d x) :
    Zone h H.δ (equilibrium p m n x) (datum p n x) := by
  obtain ⟨Z,hz,_⟩ := h.H.frozen_memory n hx
  refine Zone.limit hz.2.2 tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact H.frozen_zone hx hy hz ht

lemma Patch.reduced_zone (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) (hy : tiny p B.b H.d x)
    (ht : t ∈ Icc 0 H.d) :
    let z := contact p n m x
    Zone h H.δ (redFast ip n z t) (z.path t) := by
  intro z
  have hr := input_red h.H n hx
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    unfold redFast z
    rw [hr.red.2.1.1]
    have hy' := H.static_zone n hx hy
    rwa [equilibrium,h.H.graph] at hy'
  have ht' : t < z.T := by unfold z; linarith only [ht.2,H.time,hr.lo,h.H.hb.1]
  obtain ⟨_,hv,hu⟩ := interior_live h.H hx ⟨ht.1,ht'⟩
  refine Zone.limit (hu hp) hv ?_
  filter_upwards [Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT H.pos] with e he hs
  exact H.live n hx hy he hs.2 (div_nonneg ht.1 he.1.le)
    (by rw [mul_div_cancel₀ _ he.1.ne']; exact ht.2)

end FoldExit.Correction
