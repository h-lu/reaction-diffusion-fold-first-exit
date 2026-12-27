module

public import Solution.Phase.CompactArguments

public section

/-! # Limits at fixed slow times and at the unperturbed contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}

lemma split_limit {E : Type} [TopologicalSpace E] {f : ι → E} {v : E} (s : Set ι)
    (h₁ : Tendsto f (l ⊓ 𝓟 s) (𝓝 v)) (h₂ : Tendsto f (l ⊓ 𝓟 sᶜ) (𝓝 v)) :
    Tendsto f l (𝓝 v) := by
  have hd := h₁.sup h₂
  rwa [← inf_sup_left,sup_principal,union_compl_self,principal_univ,inf_top_eq] at hd

lemma last_time (P : Travel d x τ ρ A M K e g ξ qs) :
    Tendsto (fun i => e i*last ip m x e ρ i) atTop (𝓝 (contact p 0 m x).T) := by
  let z := contact p 0 m x
  have hf : Tendsto (fun i => slowTime z (e i) (pole ip 0 z-ρ)) atTop (𝓝 z.T) := by
    simpa only [slowTime,Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_mul,add_zero] using
      (((eta_at_zero.comp P.fine.eps).pow 2).mul_const (pole ip 0 z-ρ)).const_add z.T
  exact hf.congr' (P.fine.positive.mono fun i he => (mul_div_cancel₀ _ he.ne').symm)

lemma terminal_args (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h) :
    Tendsto (fun u : Moment => refArgs m x e u.1 u.2)
      (band P.time.2 e (last ip m x e ρ))
      (𝓝 (reducedArgs ip (contact p 0 m x) (contact p 0 m x).T)) := by
  let z := contact p 0 m x
  let χ := last ip m x e ρ
  let L := band P.time.2 e χ
  have hN := band_index P.time.2 e χ
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr P.time.2
  let s := {u : Moment | u.2 ≤ cutAt z (e u.1) M}
  have hi := band_interval P.time.2 ht e χ
  refine split_limit s (pre_args (uT:=Prod.snd) P (hN.mono_left inf_le_left)
    (right_mem_Icc.mpr (P.time.1.trans P.time.2).le)
    ((band_time P.time.2 (last_time P)).mono_left inf_le_left) ?_)
      (inner_args (uT:=Prod.snd) P J (hN.mono_left inf_le_left) ?_)
  · filter_upwards [hi.filter_mono inf_le_left,
      (show ∀ᶠ u in L ⊓ 𝓟 s, u ∈ s from eventually_mem_set.mpr (mem_inf_of_right
        (mem_principal_self s)))] with u hu hb
    exact ⟨(div_le_div_of_nonneg_right ht.1.le hu.1.le).trans hu.2.1,hb⟩
  filter_upwards [hi.filter_mono inf_le_left,
    (show ∀ᶠ u in L ⊓ 𝓟 sᶜ, u ∈ sᶜ from eventually_mem_set.mpr (mem_inf_of_right
      (mem_principal_self sᶜ)))] with u hu hb
  exact ⟨(lt_of_not_ge hb).le,hu.2.2⟩

lemma fixed_time (P : Fine e g) (S : ℝ) :
    Tendsto (fun i => e i*(S/e i)) atTop (𝓝 S) :=
  tendsto_const_nhds.congr' (P.positive.mono fun _ he => (mul_div_cancel₀ S he.ne').symm)

lemma fixed_args (P : Travel d x τ ρ A M K e g ξ qs) (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun u : Moment => refArgs m x e u.1 u.2)
      (band hS.1 e (fun i => S/e i)) (𝓝 (reducedArgs ip (contact p 0 m x) S)) := by
  let χ := fun i => S/e i
  have hN := band_index hS.1 e χ
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hS.1
  refine pre_args (uT:=Prod.snd) P hN ⟨P.time.1.le.trans hS.1.le,hS.2.le⟩
    (band_time hS.1 (fixed_time P.fine S)) ?_
  filter_upwards [band_interval hS.1 ht e χ,hN.eventually (P.pre (Ioo_subset_Ico_self hS))]
    with u hu hb
  exact ⟨(div_le_div_of_nonneg_right ht.1.le hu.1.le).trans hu.2.1,hu.2.2.trans hb.2⟩

end FoldExit.Phase
