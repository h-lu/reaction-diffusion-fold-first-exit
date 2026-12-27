module

public import Solution.Separation.LocalSignal

@[expose] public section

/-! # The two subsequence reductions and relative open neighborhoods -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Separation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Accuracy
variable {P : Set Input} {V : Set ↥(patch p B P)} {lam : Option ℝ}

def detectable (p : Model) (B : Box) (m : Family) (d : ℕ) :=
  ∀ (fast : Bool) (N : ℕ → ℕ) (e : ℕ → ℝ) (lam : Option ℝ),
    Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) → regime p fast d N e →
    allowed lam → approaches (fun i => e i*μ p (N i)) lam →
    ∃ j > (0:ℕ), ∃ x, interiorData p B x ∧
      ∀ᶠ y in 𝓝 x, interiorData p B y → finiteInput y → responds p m fast d j N e y

lemma restrict_regime (hr : regime p fast d N e) (hφ : Tendsto φ atTop atTop) :
    regime p fast d (N ∘ φ) (e ∘ φ) := by
  cases fast
  · simp only [regime,Bool.false_eq_true,ite_false] at hr ⊢
    exact hr.comp hφ
  exact hr

theorem local_pairs (hl : 0 < p.L) (hh : 1 ≤ p.h) (hd : detectable p B m d) :
    localPairs p B m d := by
  intro N e hn he
  obtain ⟨φ,hφ,fast,hr,C,hC,hf⟩ := choose_kind p d N he
  have hg : ∀ᶠ i in atTop, 0 ≤ e (φ i)*μ p (N (φ i)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp (he.comp hφ)).2,
      (hn.comp hφ).eventually (eventually_gt_atTop 0)] with i hi hni
    exact mul_nonneg (show 0 < e (φ i) from hi).le (mu_pos hl hni).le
  obtain ⟨ψ,hψ,lam,h₀,h₁⟩ := extended_subsequence hg
  have hu := hφ.comp hψ
  obtain ⟨j,_,x,hx,hy⟩ := hd fast (N ∘ (φ ∘ ψ)) (e ∘ (φ ∘ ψ)) lam (hn.comp hu) (he.comp hu)
    (restrict_regime (N:=N ∘ φ) (e:=e ∘ φ) (φ:=ψ) hr hψ) h₀ h₁
  obtain ⟨P,hp,ho,hx'⟩ := mem_nhds_iff.mp hy
  refine ⟨φ ∘ ψ,hu,patch p B P,patch_open ho,⟨⟨x,hx.mem⟩,hx',hx⟩,?_⟩
  intro V hv hne
  exact local_separation (fast:=fast) (N:=N ∘ (φ ∘ ψ)) (e:=e ∘ (φ ∘ ψ)) hl hh (hn.comp hu) (he.comp hu) hC (hψ.eventually hf) ho hv hne
    (j:=j) (fun _ hy => hp hy)

end FoldExit.Separation
