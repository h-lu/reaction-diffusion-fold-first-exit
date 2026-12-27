module

public import Solution.Probe.ProbeData

@[expose] public section

/-! # Frequency-dependent comparison of the resolution and the selected input -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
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
  {J : Upper.Context h} {r : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

def Covers (p : Model) (d : ℕ) (fast : Bool) (N : ℕ → ℕ) (e : ℕ → ℝ) :=
  ∃ C > (0:ℝ), ∀ᶠ i in atTop, resolution p (N i) d (e i) ≤ C*factor p fast d (N i) (e i)

lemma Covers.subseq (H : Covers p d fast N e) (hφ : Tendsto φ atTop atTop) :
    Covers p d fast (N ∘ φ) (e ∘ φ) :=
  let ⟨C,hC,hc⟩ := H
  ⟨C,hC,hφ.eventually hc⟩

lemma slow_covered (hr : regime p false d N e) : Covers p d false N e := by
  change Tendsto (fun i => e i*q p (N i)^d) atTop (𝓝 0) at hr
  exact ⟨2,by norm_num,(hr.eventually (gt_mem_nhds one_pos)).mono fun _ hi => slow_cover hi.le⟩

lemma Base.ready (P : Base h x j α fast) (hi : I.idx = some d) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hc : Covers p d fast N e) :
    Ready h d x (waves p fast x j α ∘ N) N e (unitSeq p fast d α N e) := by
  have hp := hn.eventually (eventually_gt_atTop 0)
  have hl := ip.rp.fc.fb.hL
  have hv := P.live hn he ⟨h.width.pos,le_rfl⟩
  have ha := P.pos
  refine ⟨hi,hn,he,?_,hv.mono (fun _ h => h.toMotion),hp.mono (fun _ h' => pair_data h.hh h'),?_⟩
  · exact (hp.and hv).mono fun _ h => change_pos hl h.1 ha h.2.param.1
  obtain ⟨C,hC,hb⟩ := hc
  refine ⟨C/α^2,by positivity,?_⟩
  filter_upwards [hp,hv,hb] with i h₁ h₂ h₃
  have hs := change_floor (fast:=fast) (d:=d) (α:=α) hl h₁ h₂.param.1
  apply h₃.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C/α^2))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end FoldExit.Probe
