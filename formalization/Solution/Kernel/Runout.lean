module

public import Solution.Kernel.TruncatedWaves

@[expose] public section

/-! # Fast time and remaining slow time after a rescaled impulse -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

structure Scaling (e l : ℕ → ℝ) : Prop where
  eps : Tendsto e atTop (𝓝[>] 0)
  pos : ∀ᶠ i in atTop, 0 < l i
  relative : Tendsto (fun i => l i/e i) atTop atTop

lemma Scaling.positive (H : Scaling e l) : ∀ᶠ i in atTop, 0 < e i :=
  H.eps.eventually self_mem_nhdsWithin

lemma Scaling.upper (H : Scaling e l) (hs : 0 < s) :
    Tendsto (fun i => l i*(s/e i)) atTop atTop := by
  simpa only [← mul_div_assoc,div_mul_eq_mul_div,mul_comm s] using H.relative.const_mul_atTop hs

lemma Scaling.lag (H : Scaling e l) (s r t : ℝ) :
    Tendsto (fun i => e i*(s/e i-(r/l i+t))) atTop (𝓝 s) := by
  have h₁ := H.relative.const_div_atTop r
  have h₂ := (tendsto_nhdsWithin_iff.mp H.eps).1.mul_const t
  have h₃ := (h₁.add h₂).const_sub s
  rw [zero_mul,add_zero,sub_zero] at h₃
  apply h₃.congr'
  filter_upwards [H.positive,H.pos] with i he hl
  field_simp

lemma Scaling.remaining (H : Scaling e l) (hs : 0 < s) (r : ℝ) :
    Tendsto (fun i => s/e i-r/l i) atTop atTop := by
  have ht := H.lag s r 0
  simp only [add_zero] at ht
  refine (ht.pos_mul_atTop hs (tendsto_inv_nhdsGT_zero.comp H.eps)).congr' ?_
  filter_upwards [H.positive] with i hi
  rw [Function.comp_apply,← div_eq_mul_inv,mul_div_cancel_left₀ _ hi.ne']

def propagate (p : Model) (s : ℝ) := heatCLM p (max s 0) (le_max_right _ _)

lemma propagate_cont (p : Model) :
    Continuous (fun z : ℝ × X => propagate p z.1 z.2) := by
  simp only [propagate,heatCLM_eq_heat]
  exact continuousOn_univ.mp (continuousOn_heat_apply_pair p
    (continuous_fst.max continuous_const).continuousOn (fun _ _ => le_max_right _ _)
    continuous_snd.continuousOn)

lemma propagate_limit (p : Model) (hs : 0 ≤ s) (hx : Tendsto x atTop (𝓝 s))
    (hu : Tendsto ξ atTop (𝓝 u)) :
    Tendsto (fun i => propagate p (x i) (ξ i)) atTop (𝓝 (heatCLM p s hs u)) := by
  have ht := ((propagate_cont p).tendsto _).comp (hx.prodMk_nhds hu)
  simpa only [Function.comp_def,propagate,heatCLM_eq_heat,max_eq_left hs] using ht

end FoldExit.Kernel
