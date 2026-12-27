module

public import Solution.SmoothInput.PairResponseLaw

public section

/-! # Uniform comparison of response quotients of different orders -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}

lemma ResponseLaw.compare (A : ResponseLaw hl B m a E' H v P)
    (A₀ : ResponseLaw hl B m a E' H₀ v P) (h : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) (hv : (flat a,v) ∈ ball p B) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, close E' (reference hl B m a H n v)
      (reference hl B m a H₀ i v) δ := by
  let S := fun x : ℕ × ℕ => close E' (reference hl B m a H x.2 v)
    (reference hl B m a H₀ x.1 v) δ
  suffices he : ∀ᶠ x in atTop, S x by
    obtain ⟨x,hx⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop x.1] with i hi
    filter_upwards [eventually_ge_atTop x.2] with n hn
    exact hx (i,n) ⟨hi,hn⟩
  by_contra hf
  obtain ⟨w,hw,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  simp only [S,close] at hb
  push Not at hb
  choose e he hh using hb
  obtain ⟨t,ht,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq (x:=e)
    (fun i => Ioo_subset_Icc_self (he i))
  have hn : Tendsto (fun i => (w (φ i)).2) atTop atTop := by
    rw [tendsto_atTop]
    intro n
    exact ((hw.comp hφ.tendsto_atTop).eventually
      (eventually_ge_atTop (0,n))).mono fun _ hi => hi.2
  have hi : Tendsto (fun i => (w (φ i)).1) atTop atTop := by
    rw [tendsto_atTop]
    intro n
    exact ((hw.comp hφ.tendsto_atTop).eventually
      (eventually_ge_atTop (n,0))).mono fun _ hi => hi.1
  have hu : ∀ᶠ i in atTop, (e ∘ φ) i ∈ Ioo 0 E' := Eventually.of_forall fun _ => he _
  have h₁ := A.along h hr hv ht hn hu hy
  have h₂ := A₀.along h hr hv ht hi hu hy
  have hd' := h₁.dist h₂
  rw [dist_self] at hd'
  obtain ⟨i,hi'⟩ := (hd'.eventually_le_const hd).exists
  exact (hh (φ i)).not_ge hi'

end FoldExit.SmoothInput
