module

public import Solution.Positive.SampleStrong

@[expose] public section

/-! # The exact linear equation for a scaled pair of solutions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

lemma pair_linear (p : Model) (he : 0 ≤ ε) (ht : 0 ≤ t) (x y : Input) (c : ℝ) :
    pairHeat p ε t (c • (y-x)) = c • (pairHeat p ε t y - pairHeat p ε t x) := by
  obtain ⟨u,v⟩ := x
  obtain ⟨u',v'⟩ := y
  simp only [pairHeat,
    ← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht),
    ← heatCLM_eq_heat p _ (mul_nonneg he ht),map_smul,map_sub,Prod.mk_sub_mk,Prod.smul_mk]

lemma scaled_sub (P : PairMild p ε s T x F₀ Y₁) (Q : PairMild p ε s T y G₀ Y₂)
    (c : ℝ) (hs : ∀ t ∈ Icc s T, G₀ t - F₀ t = A₀ t (Y₂ t-Y₁ t)) :
    PairMild p ε s T (c • (y-x)) (fun t => A₀ t (c • (Y₂ t-Y₁ t))) (fun t => c • (Y₂ t-Y₁ t)) := by
  have he (t : ℝ) (ht : t ∈ Icc s T) :
      A₀ t (c • (Y₂ t-Y₁ t)) = c • (G₀ t-F₀ t) := by rw [map_smul,hs t ht]
  refine ⟨P.pos,P.time,(Q.cont.sub P.cont).const_smul c,
    ((Q.source.sub P.source).const_smul c).congr he,?_⟩
  intro t ht
  have hi (r : ℝ) (hr : r ∈ uIcc s t) :
      pairHeat p ε (t-r) (A₀ r (c • (Y₂ r-Y₁ r))) =
        c • (pairHeat p ε (t-r) (G₀ r)-pairHeat p ε (t-r) (F₀ r)) := by
    rw [uIcc_of_le ht.1] at hr
    rw [he _ ⟨hr.1,hr.2.trans ht.2⟩,pair_linear p P.pos.le (sub_nonneg.mpr hr.2)]
  rw [intervalIntegral.integral_congr hi,intervalIntegral.integral_smul,
    intervalIntegral.integral_sub (pair_integrable p P.pos.le Q.source ht)
      (pair_integrable p P.pos.le P.source ht),P.eqn t ht,Q.eqn t ht,
    pair_linear p P.pos.le (sub_nonneg.mpr ht.1),add_sub_add_comm,smul_add]

def secantOp (hl : 0 < p.L) (m : Family) (x y : Input) (ε s : ℝ) :=
  op hl ε (state (m.run 0 ε x) s) (state (m.run 0 ε y) s)

def commonEnd (m : Family) (x y : Input) (ε : ℝ) :=
  commonTime (m.run 0 ε x) (m.run 0 ε y)

lemma secant_solution (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hp : quadraticModel p)
    (he : ε ∈ Ioo 0 E) (hx : x ∈ ball p B) (hy : y ∈ ball p B)
    (ht : t ∈ Icc 0 (commonEnd m x y ε)) (σ : ℝ) :
    let Z := scaledGap m x y ε σ
    PairMild p ε t (commonEnd m x y ε) (Z t) (fun s => secantOp hl m x y ε s (Z s)) Z := by
  have hn := ht.1.trans ht.2
  have h₁ := (run_mild h hx he).shorten ⟨hn,min_le_left _ _⟩
  have h₂ := (run_mild h hy he).shorten ⟨hn,min_le_right _ _⟩
  have hs := scaled_sub (A₀:=secantOp hl m x y ε) h₁ h₂ σ⁻¹
    (fun _ _ => secant hl hp ε _ _)
  exact hs.restrict ht.1 ht.2 le_rfl

end FoldExit.Positive
