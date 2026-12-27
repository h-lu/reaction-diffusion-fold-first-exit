module

public import Solution.Memory.Pulse

public section

/-! # Convergence to the homogeneous fold and its derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}
variable {H : LinearFeedback p} {ι : Type} {l : Filter ι}

lemma Pulse.fluct_limit : Tendsto (fun I => Q I.z.v) (atFold H A) (𝓝 0) := by
  have ht := (Pulse.amplitude (H:=H) (A:=A)).smul Pulse.field_limit
  rw [zero_smul] at ht
  exact ht.congr fun I => smul_inv_smul₀ I.slow.ne' _

lemma Pulse.critical_limit :
    Tendsto (fun I => critical (buildChart ip.rp.fc 0) I.z) (atFold H A) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (Pulse.fluct_limit (H:=H) (A:=A)).norm.const_mul ip.rp.C_f
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro I
  have hf := chart_fold_norm_le ip.rp.fc 0 I.localQ
  rw [← ip.rp.hC_f_eq] at hf
  exact hf

lemma Pulse.baseline_limit :
    Tendsto (fun I => flat (avg I.z.v)) (atFold H A) (𝓝 0) := by
  have ht := (Pulse.small (H:=H) (A:=A)).sub Pulse.duration
  rw [sub_zero] at ht
  have hu := Spectral.flatCLM.continuous.continuousAt.tendsto.comp ht
  rw [map_zero] at hu
  exact hu.congr fun I => (congrArg flat I.mean).symm

lemma Pulse.contact_limit : Tendsto (fun I => I.z.v) (atFold H A) (𝓝 0) := by
  have hu := (Pulse.fluct_limit (H:=H) (A:=A)).add Pulse.baseline_limit
  rw [add_zero] at hu
  exact hu.congr fun I => sub_add_cancel _ _

lemma apply_limit {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : ι → (D →L[ℝ] X)} {d : ι → D} {F₀ : D →L[ℝ] X} {d₀ : D}
    (hF : Tendsto F l (𝓝 F₀)) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i => F i (d i)) l (𝓝 (F₀ d₀)) := by
  have hc : Continuous (fun x : (D →L[ℝ] X) × D => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (hF.prodMk_nhds hd)

lemma lift_limit (fc : FoldChartParams p) {f : ι → ℝ} {y k : ι → X}
    (hf : Tendsto f l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) (hk : Tendsto k l (𝓝 w)) :
    let g := buildChart fc 0
    Tendsto (fun i => liftV g (f i) (y i) (k i)) l (𝓝 (liftV g 0 0 w)) := by
  intro g
  obtain ⟨M,hM⟩ := surface_bounds fc
  have hd : ContinuousAt (fderiv ℝ (surface g)) (0,0) :=
    ((hM.point 0 0 (by rw [norm_zero]; exact fc.fb.gp.hR_pos)).derivative.diff
      (by decide)).continuousAt
  exact apply_limit (hd.tendsto.comp (hf.prodMk_nhds hy)) ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds hk)

end FoldExit.Memory
