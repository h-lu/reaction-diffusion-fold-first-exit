module

public import Solution.SmoothInput.StabilityRules

public section

/-! # Uniform control of the reduced profile by compactness of the relative rate -/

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

lemma uniform_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (hd : 0 < δ) :
    ∀ᶠ w in 𝓝 v, (flat a,w) ∈ ball p B → ∀ r > (0:ℝ),
      dist (profile hl B m a w (some r)) (profile hl B m a v (some r)) ≤ δ := by
  by_contra hf
  rw [not_eventually] at hf
  obtain ⟨ws,hw,hi⟩ := exists_seq_forall_of_frequently hf
  push Not at hi
  choose h₁ r hp hx using hi
  obtain ⟨φ,hφ,lam,ha,hlam⟩ := extended_subsequence (g:=r)
    (Eventually.of_forall fun i => (hp i).le)
  have ht : ∀ᶠ i in atTop, 0 < (r ∘ φ) i := Eventually.of_forall fun _ => hp _
  have hs := profile_limit hl h hr hv (uₙ:=ws ∘ φ)
    (Eventually.of_forall fun _ => h₁ _) (hw.comp hφ) ht hlam ha
  have hc := hs.dist (fixed_profile hl h hr hv ht hlam ha)
  rw [dist_self] at hc
  obtain ⟨i,hi⟩ := (hc.eventually_le_const hd).exists
  exact (hx (φ i)).not_ge hi

lemma profile_stable (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hu : contained p B a U) (hv : (flat a,v) ∈ ball p B) (hn : 0 < n) (E' : ℝ) :
    stableAt B.b E' U (fun w t => profile hl B m a w (some (t*μ p n))) v := by
  intro δ hd
  filter_upwards [uniform_profile hl h hr hv hd] with w hw hs hm t ht
  exact hw (hu w hs hm) _ (mul_pos ht.1 (mu_pos hl hn))

lemma centered_stable (hl : 0 < p.L) (J : Upper.Context h) (hr : B.δ < W.radius)
    (q : Interval h E') (hu : contained p B a U) (hv : (flat a,v) ∈ ball p B)
    (hn : 0 < energy p n v) :
    stableAt B.b E' U (centered hl B m a n) v := by
  have hn' : 0 < n := by
    by_contra! h'
    have he := Nat.eq_zero_of_le_zero h'
    simp [he,energy,FoldExit.omega,mu_zero] at hn
  exact (normalized_stable J q hu hv hn).difference (profile_stable hl h hr hu hv hn' E')

end FoldExit.SmoothInput
