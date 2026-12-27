module

public import Solution.Boundary.WitnessCases

@[expose] public section

/-! # Nonzero slow derivative of the fast equation on small entry levels -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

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
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

def transversal (p : Model) (b : ℝ) := dy p.f (center p b,b,0) ≠ 0

lemma transversal_near (ha : admissible p) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), center p b ∈ Ioo (-(2*Real.sqrt b)) (-(Real.sqrt b/2)) →
      transversal p b := by
  have hh : dy p.f 0 = -1 := d2_f_eq_neg_one ha
  have hd : ContDiffAt ℝ ∞ (dy p.f) 0 := partial_smooth (smooth_fast ha) (0,1,0)
  have he := hd.continuousAt.eventually (eventually_ne_nhds
    (show dy p.f 0 ≠ 0 from hh.trans_ne (by norm_num)))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp he
  have ht : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := ht.sqrt.const_mul 2
  rw [Real.sqrt_zero,mul_zero] at hs
  filter_upwards [Ioo_mem_nhdsGT hδ,hs.eventually (gt_mem_nhds hδ)] with b hb hs' hc
  apply h
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  change max ‖center p b‖ ‖(b,(0:ℝ))‖ < δ
  rw [Prod.norm_def,Real.norm_eq_abs]
  change max |center p b| (max ‖b‖ ‖(0:ℝ)‖) < δ
  rw [Real.norm_eq_abs,abs_of_pos hb.1,norm_zero]
  exact max_lt (abs_lt.mpr ⟨(neg_lt_neg hs').trans hc.1,hc.2.trans
    (by have := Real.sqrt_nonneg b; linarith)⟩) (max_lt hb.2 hδ)

lemma restrict_transversal {P : Box → ℝ → Prop} (ha : admissible p)
    (hs : small p fun D e => transversal p D.b → P D e) : small p P := by
  obtain ⟨l,hl,h⟩ := hs
  obtain ⟨d,hd,hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl).mp (transversal_near ha)
  refine ⟨min l d,lt_min hl hd,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,hf⟩ := h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
    ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have hp : transversal p b :=
    hw (show b ∈ Ioo 0 d from ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩) hc
  exact ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,fun r hr δ hδ => hf r hr δ hδ hp⟩

def separates (p : Model) :=
  ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
    {h : Setup ip B m E b θ I}, Upper.Context h → ∀ W : Sensitivity.Domain ip B m,
    B.δ < W.radius → transversal p B.b → ∀ d, Separate p B d →
    ¬ invisible ip.rp.fc.fb.hL B m (Principal.weight p false d p.f) (Principal.weight p false d p.g)

theorem criteria (ha : admissible p) (hs : separates p) :
    nonAffine p (fun D f s d => sharp p D f s d ∧ targets p D f d) := by
  apply Entry.positive_index ha
  apply restrict_transversal ha
  apply SmoothInput.from_domain ha
  intro ip B m E b θ I h J W hw
  by_cases hy : transversal p B.b
  · obtain ⟨b',θ',h',⟨J'⟩,ht⟩ := Expansion.shrink J
    have hv : ∀ d, I.idx = some d → Probe.Both h' W d := by
      intro d hi
      have he := J'.idx.trans hi
      apply PositiveIndex.from_witness J' ht hw hi
      intro fast hf
      cases fast
      · by_contra hn
        exact hs J' W hw hy d (separate_of_failure ha J' hw hy he hn)
          (invisible_of_failure J' hw hn)
      exact fast_witness ha J' hw hy he (hf rfl)
    obtain ⟨r,hr,δ,hδ,s,he,hq⟩ := Probe.both_results ha J' hw hv
    exact ⟨r,hr,δ,hδ,s,he,fun r' hr' δ' hδ' _ => hq r' hr' δ' hδ'⟩
  exact ⟨B.r,J.fast,B.δ,J.slow,E,⟨h.H.hE,le_rfl⟩,fun _ _ _ _ he => (hy he).elim⟩

end FoldExit.Boundary
