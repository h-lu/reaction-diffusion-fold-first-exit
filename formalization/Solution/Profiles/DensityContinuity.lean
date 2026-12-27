module

public import Solution.Profiles.TestsFromStops

@[expose] public section

/-! # Strong continuity of the density along bounded smooth perturbations -/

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
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


def represented (p : Model) (B : Box) (m : Family) (v : X) :=
  represents p (clock B m (down p v)) (gradient p B m (down p v))

lemma near_represented (J : Upper.Context h) (hw : B.δ < W.radius) :
    ∀ᶠ v in nearMean B.b, represented p B m v := by
  obtain ⟨H⟩ := Correction.patch_exists J
  filter_upwards [nearby J H.pos] with v hv
  exact gradient_spec (x:=constantFast p B v) H hw hv.1 hv.2

lemma density_bound (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ᶠ v in nearMean B.b, Smoothing.atInput p 4 (constantFast p B v) A →
      Sob p 2 (gradient p B m (down p v)) C := by
  let S := {v : X | Smoothing.atInput p 4 (constantFast p B v) A}
  let L := nearMean B.b ⊓ Filter.principal S
  have hv : Tendsto id L (nearMean B.b) := tendsto_id.mono_left inf_le_left
  have hd : Tendsto (fun v => (1:ℝ) • (down p (id v) - flat B.b)) L (𝓝 0) := by
    simpa only [one_smul,sub_self] using ((Density.down_limit (p:=p) h.hh hv).sub_const (flat B.b))
  have hi : ∀ᶠ v in L, id v ∈ S := eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)
  obtain ⟨C,hC,hb⟩ := scaled_sob (k:=2) ha J hw hv hd hA hi
  refine ⟨C,hC,(eventually_inf_principal (s:=S)).mp ?_⟩
  simpa only [id_eq,one_smul] using hb

lemma density_continuous (h : Setup ip B m E b θ I) (hw : B.δ < W.radius)
    (ht : Tendsto vs l (𝓝 v)) (hx : constantFast p B v ∈ ball p B) (hr : represented p B m v)
    (hi : ∀ᶠ i in l, constantFast p B (vs i) ∈ ball p B ∧ represented p B m (vs i) ∧
      Sob p 2 (gradient p B m (down p (vs i))) C) :
    Tendsto (fun i => gradient p B m (down p (vs i))) l (𝓝 (gradient p B m (down p v))) := by
  refine coordinate_strong ip.rp.fc.fb.hL ?_ (hi.mono fun _ h => h.2.2)
  intro j
  have hc : Tendsto (fun i => constantFast p B (vs i)) l (𝓝 (constantFast p B v)) :=
    tendsto_const_nhds.prodMk_nhds ht
  have hb := ball_response_eventually h hw (hi.mono fun _ hi => hi.1) hx hc
    (tendsto_const_nhds (x:=axis j))
  unfold represented at hr
  rw [hr.coordinate]
  have hf : Continuous (fun y : Exit => y.1) := continuous_fst
  refine (((hf.tendsto _).comp hb).const_mul (q p j)).congr' ?_
  filter_upwards [hi] with i hh
  have hm := hh.2.1
  unfold represented at hm
  rw [hm.coordinate]; rfl

end FoldExit.Profiles
