module

public import Solution.Wide.ExampleSeed

public section

/-! # All simultaneous limits of the added pair in the specified example -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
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
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

theorem added_joint (D : Background h a v) (J : Upper.Context h) (hw : B.δ < W.radius)
    (q : SmoothInput.Interval h E') (hH : p.h < H) (hl : 0 < p.L)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0)) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ p (N i)) lam) :
    Tendsto (fun i => SmoothInput.added p m a H (N i) v (e i)) atTop
      (𝓝 (Sampling.profile hl B m a v lam)) := by
  obtain ⟨τ,_,⟨S⟩⟩ := D.interval J H one_pos
  obtain ⟨R₁⟩ := (ball_member h.hh hw D.base).linearized
  obtain ⟨hg,hz⟩ := wave_rates hl (Nat.zero_lt_of_lt hH) one_pos hn
  have P := added_seed (lam:=some 0) D S hH hl hn (self_fine hg)
    (show (0:ℝ) ≤ 0 from le_rfl) hz hw R₁
  have A := data_of_seed P hw q
  have hm : ∀ᶠ i in atTop, 0 ≤ μ p (N i) :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => (mu_pos hl hi).le
  refine A.all_limit (f:=Sampling.profile hl B m a v) hg hm hz ?_ he ha hr
  intro φ e' hφ hf l h₁ h₂
  exact fine_added (N:=N ∘ φ) (e:=e') D S hH hl (hn.comp hφ) hf h₁ h₂ hw R₁

lemma response_laws (ha : admissible p) (hp : Impulse.quadraticModel p)
    (J : Upper.Context h) (hw : B.δ < W.radius) (q : SmoothInput.Interval h E') :
    ∃ c ∈ Ioc 0 E', ∃ H₀, SmoothInput.laws ha.1 B m b c H₀ := by
  obtain ⟨c,hc,Y,hy⟩ := Positive.live_range J q
  refine ⟨c,hc,p.h+1,Nat.lt_succ_self _,?_⟩
  intro a v hx hn hs hr
  have D : Background h a v := ⟨hp,hx,hn,hs,hr⟩
  obtain ⟨P,hP⟩ := Positive.positive_law D hy
  refine ⟨P,?_⟩
  intro H hH
  exact ⟨fun _ _ h₁ h₂ _ h₃ h₄ => added_joint D J hw q hH ha.1 h₁ h₂ h₃ h₄,hP H hH⟩

theorem smooth_example (hl : 0 < L) (hh : 1 ≤ n) :
    small (exampleModel L n) (limits (exampleModel L n)) := by
  have ha := Sampling.example_admissible hl hh
  have hp := Impulse.specific L n
  apply SmoothInput.example_transfer ha hp.1
  intro ip B m E b θ I h J W hw s q
  exact response_laws ha hp J hw q

end FoldExit.Wide
