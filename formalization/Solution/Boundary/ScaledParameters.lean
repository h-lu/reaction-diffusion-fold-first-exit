module

public import Solution.Boundary.EndpointChart

@[expose] public section

/-! # Uniform variation along the local inverse at small positive scale -/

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

def sweep : Filter Params := 𝓝 (0:Plane) ×ˢ 𝓝[>] (0:ℝ)

def request (y : Params) : Params := (y.2 • y.1,y.2)

def ratio (y : Params) : ℝ := y.2⁻¹

lemma request_limit : Tendsto request sweep (𝓝 0) := by
  have ht : Tendsto Prod.snd sweep (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx : Tendsto Prod.fst sweep (𝓝 (0:Plane)) := tendsto_fst
  have hh := (ht.smul hx).prodMk_nhds ht
  rw [zero_smul,Prod.mk_zero_zero] at hh
  exact hh

lemma request_scaled : Tendsto (fun y => ratio y • request y) sweep (𝓝 ((0:Plane),(1:ℝ))) := by
  have hx : Tendsto Prod.fst sweep (𝓝 (0:Plane)) := tendsto_fst
  refine (hx.prodMk_nhds (tendsto_const_nhds (x:=1))).congr' ?_
  have ht : ∀ᶠ y in sweep, 0 < y.2 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [ht] with y hy
  simp only [ratio,request,Prod.smul_mk,inv_smul_smul₀ hy.ne',smul_eq_mul,inv_mul_cancel₀ hy.ne']

variable (F : Frame ip B m a c) {ds : Params → Params}

lemma Frame.paths (J : Upper.Context h) (W : Sensitivity.Domain ip B m) :
    ∃ ds : Params → Params, Tendsto ds sweep (𝓝 0) ∧
      Tendsto (fun y => ratio y • ds y) sweep (𝓝 ((0:Plane),(1:ℝ))) ∧
      ∀ᶠ y in sweep, F.chart (ds y) = request y := by
  obtain ⟨f,hf,hd,he⟩ := F.invert J W
  have ht := hd.continuousAt.tendsto.comp request_limit
  rw [hf] at ht
  have hh := (hasFDerivWithinAt_univ.mpr hd).lim request_limit
    (Eventually.of_forall fun _ => mem_univ _) request_scaled
  simp only [hf,zero_add,sub_zero,ContinuousLinearMap.id_apply] at hh
  exact ⟨f ∘ request,ht,hh,request_limit.eventually he⟩

lemma Frame.path_limit (hd : Tendsto ds sweep (𝓝 0)) :
    Tendsto (fun y => F.entry (ds y)) sweep (nearMean B.b) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => F.mean _⟩
  have ht := ((F.raw.continuous.tendsto _).comp hd).const_add (flat B.b)
  rw [map_zero,add_zero] at ht
  exact ht

lemma Frame.path_scaled (hh : 1 ≤ p.h)
    (hd : Tendsto (fun y => ratio y • ds y) sweep (𝓝 ((0:Plane),(1:ℝ)))) :
    Tendsto (fun y => ratio y • (FoldExit.down p (F.entry (ds y)) - flat B.b)) sweep
      (𝓝 (FoldExit.down p F.last.raw)) := by
  have ht := (F.slow.continuous.tendsto _).comp hd
  have he : F.slow ((0:Plane),(1:ℝ)) = FoldExit.down p F.last.raw := by
    simp [slow,combine_apply]
  rw [he] at ht
  simpa only [Function.comp_def,F.down hh,add_sub_cancel_left,map_smul] using ht

lemma Frame.bounded (hh : 1 ≤ p.h) :
    ∃ C ≥ (0:ℝ), ∀ᶠ y in 𝓝 (0:Params),
      Smoothing.atInput p 6 (constantFast p B (F.entry y)) C := by
  obtain ⟨A,hA⟩ := F.first.bound
  obtain ⟨C,hC⟩ := F.next.bound
  obtain ⟨D,hD⟩ := F.last.bound
  let M := max |center p B.b| (|B.b| + (A+C+D))
  refine ⟨M,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  have hc : Continuous (fun y : Params => |y.1.1| + |y.1.2| + |y.2|) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually_le_const (u:=1) (by simp)] with y hy
  simp only [Smoothing.atInput,constantFast,down_flat hh,F.down hh,slow,combine_apply]
  have h₁ := (sob_smul hA y.1.1).mono (mul_le_of_le_one_left hA.nn
    (by linarith only [hy,abs_nonneg y.2,abs_nonneg y.1.2] : |y.1.1| ≤ 1))
  have h₂ := (sob_smul hC y.1.2).mono (mul_le_of_le_one_left hC.nn
    (by linarith only [hy,abs_nonneg y.2,abs_nonneg y.1.1] : |y.1.2| ≤ 1))
  have h₃ := (sob_smul hD y.2).mono (mul_le_of_le_one_left hD.nn
    (by linarith only [hy,abs_nonneg y.1.1,abs_nonneg y.1.2] : |y.2| ≤ 1))
  exact ⟨(sob_flat _ _ _).mono (le_max_left _ _),
    (sob_add (sob_flat _ _ _) (sob_add (sob_add h₁ h₂) h₃)).mono (le_max_right _ _)⟩

end FoldExit.Boundary
