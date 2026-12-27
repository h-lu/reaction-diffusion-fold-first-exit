module

public import Solution.Quadrature.VanishingPowers

@[expose] public section

/-! # Three derivatives in displacement along the uncut scalar speed -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Bounds d₀}

abbrev trace (f : ℕ → ℝ × X → ℝ) (z : Test d₀) (k : ℕ) (x : ℝ) :=
  f k (mean z k+x,(stage z k).v)

lemma trace_deriv {f : ℕ → ℝ × X → ℝ} (hf : controlled ip.rp.fc.fb.gp f (j+1))
    (z : Test d₀) (k : ℕ) (t : ℝ) :
    HasDerivAt (trace f z k) (trace (vary f) z k t) t := by
  obtain ⟨_,_,hh⟩ := hf
  have hv := hist_mem.mp (domain_hist (base_domain z k))
  have he := (hh k (mean z k+t,(stage z k).v) (hist_mem.mpr hv)).diff (Nat.succ_pos _)
  exact he.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id' t).const_add (mean z k)).prodMk (hasDerivAt_const t (stage z k).v))

abbrev first (z : Test d₀) (k : ℕ) := trace (vary (meanMap ip.rp.fc)) z k
abbrev second (z : Test d₀) (k : ℕ) := trace (vary (vary (meanMap ip.rp.fc))) z k
abbrev third (z : Test d₀) (k : ℕ) := trace (vary (vary (vary (meanMap ip.rp.fc)))) z k

lemma speed_deriv (J : Bounds d₀) (z : Test d₀) (k : ℕ) (ht : t ∈ Icc 0 (width z k)) :
    HasDerivAt (speedAt z k) (first z k t) t := by
  have hc : Tendsto (fun x => mean z k + x) (𝓝 t) (𝓝 (mean z k+t)) :=
    (continuousAt_const.add continuousAt_id).tendsto
  exact (trace_deriv (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp) z k t).congr_of_eventuallyEq
    ((extended_mean ip.rp.fc.fb.hL k (J.frames z k t ht).valid).comp_tendsto hc).symm

lemma speed_jet (J : Bounds d₀) (z : Test d₀) (k : ℕ) :
    Jet3 (speedAt z k) (width z k) (curvature z k) (first z k) (second z k) (third z k) := by
  have ht := (contact_point J.F.box.layer h.hh k z.member).1
  have hf := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  refine ⟨?_,?_,?_,fun _ => speed_deriv J z k,fun x _ => trace_deriv hf.vary_step z k x,
    fun x _ => trace_deriv hf.vary_step.vary_step z k x⟩
  · rw [speedAt,frozenSpeed,add_zero]
    exact ht.zero
  · obtain ⟨_,_,hb⟩ := hf
    rw [first,trace,add_zero,vary_eq (f := meanMap ip.rp.fc) (n := k)
      ((hb k _ (domain_hist ht.inside)).diff (by decide)),
      (extended_mean ip.rp.fc.fb.hL k ht.inside).deriv_eq]
    exact ht.tangent
  rw [second,trace,add_zero,PoleData.curvature,chart,(velocity_variations (base_domain z k)).1]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end FoldExit.Quadrature
