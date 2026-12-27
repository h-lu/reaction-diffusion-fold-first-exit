module

public import Solution.Profiles.MeanCorrection

@[expose] public section

/-! # Lifting a smooth, mean-corrected family to the entrance space -/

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

def shape (p : Model) (x : Input) :=
  smooth p x.1 ∧ smooth p x.2 ∧ lap p x.1 (-x.2)

variable {R : SlowValue p B} (P : Compensation R x y)

def Compensation.data (s : ℝ) := adjusted x y P.amp s

def Compensation.offset (s : ℝ) := applyLaw p R.law (P.data s)

def Compensation.entry (s : ℝ) := flat B.b + liftEntry p (P.offset s)

lemma Compensation.initial : P.data 0 = 0 := by simp [data,adjusted,P.zero,section_apply]

lemma Compensation.variation : HasDerivAt P.data x 0 := by
  have ht := (sectionMap x y).hasFDerivAt.comp_hasDerivAt
    (f:=fun s => (s,P.amp s)) (l:=sectionMap x y) 0 ((hasDerivAt_id' _).prodMk P.tangent)
  rw [section_apply,one_smul,zero_smul,add_zero] at ht
  exact ht

lemma Compensation.tends : Tendsto P.data (𝓝 0) (𝓝 0) := by
  have he := P.variation.continuousAt.tendsto
  rwa [P.initial] at he

lemma Compensation.law_deriv (hl : 0 < p.L) :
    HasDerivAt P.offset (lawD R.law x) 0 ∧ P.offset 0 = 0 := by
  obtain ⟨L₀⟩ := local_of_near p R.smooth
  have he : HasFDerivAt (applyLaw p R.law) (lawD R.law) (P.data 0) := by
    rw [P.initial]; exact (L₀.strict hl).hasFDerivAt
  exact ⟨he.comp_hasDerivAt (f:=P.data) (l:=applyLaw p R.law) 0 P.variation,
    by rw [offset,P.initial,L₀.zero hl R.law_zero]⟩

lemma Compensation.small (hl : 0 < p.L) (hx : shape p x) (hy : shape p y)
    (k : ℕ) (hδ : 0 < δ) : ∀ᶠ s in 𝓝 0, Sob p k (P.offset s) δ := by
  obtain ⟨L₀⟩ := local_of_near p R.smooth
  obtain ⟨M,_,hm⟩ := tame_reaction hl L₀.reg (k+2) L₀.small.le L₀.cover
  let C := normS p ((↑(k+2:ℕ):ℝ)+1) x.1 + normS p ((↑(k+2:ℕ):ℝ)+1) x.2
  let D := normS p ((↑(k+2:ℕ):ℝ)+1) y.1 + normS p ((↑(k+2:ℕ):ℝ)+1) y.2
  have h₁ := SmoothInput.smooth_order hx.1 (k+2)
  have h₂ := SmoothInput.smooth_order hx.2.1 (k+2)
  have h₃ := SmoothInput.smooth_order hy.1 (k+2)
  have h₄ := SmoothInput.smooth_order hy.2.1 (k+2)
  obtain ⟨a,ha,hs⟩ := small_from_tail hl k (M*(1+(C+D))) hδ
  have ht := (P.law_deriv hl).1.continuousAt.tendsto.norm
  rw [(P.law_deriv hl).2,norm_zero] at ht
  have hu := P.tangent.continuousAt.tendsto.abs
  rw [P.zero,abs_zero] at hu
  filter_upwards [P.tends.eventually L₀.near,ht.eventually_le_const ha,
    hu.eventually_le_const one_pos,Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos]
    with s hr he hb hq
  have hle : |s| ≤ 1 := (abs_lt.mpr hq).le
  have hf : Fields p (k+2) (P.data s).1 (P.data s).2 (C+D) := by
    simp only [data,adjusted,section_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    constructor
    · exact (sob_add (sob_smul h₁ s) (sob_smul h₃ (P.amp s))).mono (add_le_add
        ((mul_le_of_le_one_left h₁.nn hle).trans (le_add_of_nonneg_right h₂.nn))
        ((mul_le_of_le_one_left h₃.nn hb).trans (le_add_of_nonneg_right h₄.nn)))
    exact (sob_add (sob_smul h₂ s) (sob_smul h₄ (P.amp s))).mono (add_le_add
      ((mul_le_of_le_one_left h₂.nn hle).trans (le_add_of_nonneg_left h₁.nn))
      ((mul_le_of_le_one_left h₄.nn hb).trans (le_add_of_nonneg_left h₃.nn)))
  simpa only [flat_zero,sub_zero] using! hs (c:=0)
    (hm hr.small hr.fast hr.slow hf.fast hf.slow) (by rw [flat_zero,sub_zero]; exact he)

end FoldExit.Profiles
