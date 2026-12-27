module

public import Solution.Quadrature.SmoothReaction

@[expose] public section

/-! # Derivative of the outgoing frozen slow source -/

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
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

abbrev face (ip : IncomingParams p) (k : ℕ) (v : X) (a : ℝ) :=
  (chart ip k).U a v

abbrev sourceRate (ip : IncomingParams p) (k : ℕ) (v : X) (a : ℝ) :=
  fderiv ℝ (fun w => FoldExit.G p k 0 w v) (face ip k v a)
    (tangentMap ip.rp.fc k a v)

lemma face_range (hr : Region ip R) (hf : Frame ip k z a) :
    Range p R ip.R_inc 0 (face ip k z.v a) z.v :=
  ⟨hr.cover,by rw [abs_zero]; exact hr.pos.le,hf.fast.le,hf.slow.le⟩

lemma face_safe (hf : Frame ip k z a) :
    safe p 0 (face ip k z.v a) z.v :=
  ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ hf.fast hf.slow

lemma sourceRate_eq (hr : Region ip R) (hf : Frame ip k z a) :
    sourceRate ip k z.v a =
      proj k (FoldExit.Q (specMul p (react p (dx p.g) 0 (face ip k z.v a) z.v)
        (tangentMap ip.rp.fc k a z.v))) := by
  rw [sourceRate,fderiv_G_u ip.rp.fc.fb.hL k (face_safe hf),
    ← derivative_product ip.rp.fc.fb.hL (hr.slow.partial (1,0,0)) (face_range hr hf)]
  rfl

lemma source_derivative (hf : Frame ip k z a) :
    HasDerivAt (fun x => source p k (chart ip k) x z.v) (sourceRate ip k z.v a) a := by
  obtain ⟨_,_,hb⟩ := surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hd : DifferentiableAt ℝ (face ip k z.v) a :=
    ((hb k _ (domain_hist hf.valid)).diff (by decide)).comp
      (f := fun x : ℝ => (x,z.v)) a (differentiableAt_id.prodMk (differentiableAt_const _))
  have hg : DifferentiableAt ℝ (fun u => FoldExit.G p k 0 u z.v) (face ip k z.v a) :=
    ((contDiffAt_G ip.rp.fc.fb.hL k (face_safe hf)).differentiableAt (by simp)).comp
      (f := fun u : X => ((0:ℝ),u,z.v)) _
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  exact hg.hasFDerivAt.comp_hasDerivAt (l := fun u => FoldExit.G p k 0 u z.v) a hd.hasDerivAt

lemma derivative_at (J : Bounds d₀) (z : Test d₀) (k : ℕ) (ht : t ∈ Icc 0 (width z k)) :
    HasDerivAt (slowAt z k) (sourceRate ip k (stage z k).v (mean z k+t)) t := by
  have ha := (source_derivative (J.frames z k t ht)).scomp t ((hasDerivAt_id' t).const_add (mean z k))
  rw [one_smul] at ha
  exact ha.sub_const (slow p k (chart ip k) (stage z k).v)

lemma slow_zero (z : Test d₀) (k : ℕ) : slowAt z k 0 = 0 := by
  have he : (chart ip k).low (stage z k).v = critical (chart ip k) (stage z k) :=
    (input_red h.H k z.member).contact_low
  rw [slowAt,frozenDiff,add_zero,← he]
  exact sub_self _

end FoldExit.Quadrature
