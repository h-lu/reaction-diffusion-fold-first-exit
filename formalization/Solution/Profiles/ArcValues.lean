module

public import Solution.Profiles.QuietArc

@[expose] public section

/-! # The exact state on the observed segment -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


def SlowValue.path (R : SlowValue p B) (j : ℕ) (s : ℝ) :=
  B.b + R.shift (s,μ p j * s)

lemma SlowValue.base (R : SlowValue p B) (j : ℕ) : R.path j 0 = B.b := by
  simp only [path,mul_zero,Prod.mk_zero_zero,R.zero,add_zero]

lemma SlowValue.path_regular (R : SlowValue p B) (j : ℕ) :
    (∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (R.path j) s) ∧
    ∀ᶠ s in 𝓝 (0:ℝ), p.f (center p B.b+s,R.path j s,0) = μ p j*s := by
  have hc : Continuous (fun s : ℝ => (s,μ p j*s)) := by fun_prop
  have ht := hc.tendsto (0:ℝ)
  simp only [mul_zero,Prod.mk_zero_zero] at ht
  refine ⟨?_,ht.eventually R.equation⟩
  filter_upwards [ht.eventually R.regular] with s hs
  exact continuousAt_const.add (hs.continuousAt.comp (f:=fun s => (s,μ p j*s)) hc.continuousAt)

variable {R : SlowValue p B} (P : Compensation R (primary p j) (secondary p j))


lemma Compensation.arc_data (hl : 0 < p.L) (hj : 0 < j) (s : ℝ) (ht : t ∈ Ioc 0 stop) :
    value p (P.data s).1 (arc p j t) = s*Real.cos t ∧
    value p (P.data s).2 (arc p j t) = μ p j * (s*Real.cos t) := by
  obtain ⟨hc,hd⟩ := quiet hl hj ht
  simp only [data,adjusted,section_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    value_add hl,value_smul,hc,hd,mul_zero,add_zero]
  simp only [primary,value_smul,cosine_value hl hj]
  exact ⟨trivial,by ring⟩

lemma Compensation.arc_state (J : Upper.Context h) (W : Sensitivity.Domain ip B m) (hj : 0 < j) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ t ∈ Ioc 0 stop,
      value p ((m.graph 0).lower (down p (P.entry s))) (arc p j t) = center p B.b + s*Real.cos t ∧
      value p (down p (P.entry s)) (arc p j t) = R.path j (s*Real.cos t) := by
  have hl := ip.rp.fc.fb.hL
  have hx := primary_shape p j
  have hy := secondary_shape hl j
  filter_upwards [P.stationary J W hx hy,P.pointwise hl h.hh hx hy] with s hs he t ht
  obtain ⟨hu,hv⟩ := P.arc_data hl hj s ht
  have hh := (he _ (quarter_mem hl hj (Ioc_subset_Icc_self ht))).1
  rw [hs,fast,value_add hl,Spectral.value_flat,hu]
  rw [hu,hv] at hh
  exact ⟨rfl,hh⟩

end FoldExit.Profiles
