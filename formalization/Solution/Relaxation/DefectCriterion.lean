module

public import Solution.Relaxation.DefectMass

@[expose] public section

/-! # A pointwise consistency criterion for the comparison trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}

lemma product_tendsto {U V : ℕ → X} (hl : 0 < p.L)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun i => mulX p (U i) (V i)) atTop (𝓝 (mulX p u v)) :=
  apply_limit (((mulXCLM p hl).continuous.tendsto u).comp hu) hv

def Matches (m : Family) (x : Input) (tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w) (s : ℝ) :=
  ∃ u v ξ η : X,
    Tendsto (fun i => (m.run 0 (e i) x).u (s/e i)) atTop (𝓝 u) ∧
    Tendsto (fun i => (m.run 0 (e i) x).v (s/e i)) atTop (𝓝 v) ∧
    Tendsto (fun i => (tr i).ξ (s/e i)) atTop (𝓝 ξ) ∧
    Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 η) ∧
    Tendsto (fun i => (tr i).f (s/e i)) atTop (𝓝 (fastLinear p u ξ η)) ∧
    Tendsto (fun i => (tr i).g (s/e i)) atTop (𝓝 (slowLinear p u v ξ η))

lemma Matches.limit (P : Matches m x tr s) (hl : 0 < p.L) :
    Tendsto (fun i => (tr i).defect (m.run 0 (e i) x) (s/e i)) atTop (𝓝 0) := by
  obtain ⟨u,v,ξ,η,hu,hv,hξ,hη,hf,hg⟩ := P
  have h₁ := ((product_tendsto hl (hu.const_smul (2:ℝ)) hξ).sub hη).sub hf
  have h₂ := (product_tendsto hl (product_tendsto hl hv hv) hξ).add
    (product_tendsto hl ((product_tendsto hl hu hv).const_smul (2:ℝ)) hη)
  have h₃ := ((QCLM.continuous.tendsto _).comp h₂).sub hg
  have h₄ := h₁.norm.add h₃.norm
  simp only [fastLinear,slowLinear,Function.comp_def,QCLM_eq_Q,sub_self,norm_zero,add_zero] at h₄
  exact h₄

lemma accurate_of_matches
    (ht : 0 < τ) (P : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (hb : ∀ᶠ i in atTop, Bounded (tr i) C)
    (h₀ : ∀ᶠ i in atTop, (tr i).ξ 0 = 0) (hm : ∀ s ∈ Ioc 0 τ, Matches m x tr s) :
    Accurate m x tr := by
  constructor
  · refine (tendsto_const_nhds (x:=(0:ℝ))).congr' ?_
    filter_upwards [h₀] with i hi
    rw [hi,norm_zero,mul_zero]
  refine mass_limit (C:=defectCap ip C) ht ?_ (fun s hs => (hm s hs).limit ip.rp.fc.fb.hL)
  filter_upwards [P,hb] with i hi hi'
  exact ⟨hi.param.1,(tr i).regular hi,fun _ ht' => defect_bound hi _ hi' ht'⟩

lemma extend_trials (p : Model) (w : X) (ht : 0 < τ) (e : ℕ → ℝ)
    (A : ∀ i, Trial p (e i) (τ/e i) w → Prop)
    (ha : ∀ i, 0 < e i → ∃ D, A i D) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, ∀ i, 0 < e i → A i (tr i) := by
  refine Classical.axiomOfChoice (r:=fun i D => 0 < e i → A i D) ?_
  intro i
  by_cases hi : 0 < e i
  · obtain ⟨D,hd⟩ := ha i hi
    exact ⟨D,fun _ => hd⟩
  have ht' : τ/e i ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hi)
  have hs : (Icc (0:ℝ) (τ/e i)).Subsingleton :=
    fun _ ha _ hb => (ha.1.antisymm (ha.2.trans ht')).symm.trans (hb.1.antisymm (hb.2.trans ht'))
  let f : ℝ → X := fun _ => 0
  have hf := frozen (p:=p) (z:=0) (w:=0) (fun j => by simp) (le_refl (0:ℝ))
  exact ⟨⟨f,fun t => heat p (e i*t) w + advance p (e i) f t,f,f,
    mild_mono hf (Icc_subset_Icc_right ht'),fun _ _ => rfl,hs.continuousOn _,
    continuousOn_const,continuousOn_const⟩,fun h => (hi h).elim⟩

end FoldExit.Relaxation
