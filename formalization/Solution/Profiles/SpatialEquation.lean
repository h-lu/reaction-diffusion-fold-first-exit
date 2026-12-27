module

public import Solution.Profiles.UniformApproximation

@[expose] public section

/-! # The pointwise Neumann equation for the propagated density -/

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


def site (p : Model) (m : Family) (v : X) (t : ℝ) : Plane :=
  (value p ((m.graph 0).lower v) t,value p v t)

def forcing (hl : 0 < p.L) (B : Box) (m : Family) (v : X) :=
  -(mulX p (react p (dx p.g) 0 ((m.graph 0).lower v) v) (gradient p B m v) +
    mulX p (react p (dx p.f) 0 ((m.graph 0).lower v) v) (propagated hl B m v))

lemma forcing_value (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ht : t ∈ domK p) :
    let v := down p x.2
    let hl := ip.rp.fc.fb.hL
    value p (forcing hl B m v) t =
      -(zeroParam (dx p.g) (site p m v t) * value p (gradient p B m v) t +
        zeroParam (dx p.f) (site p m v t) * value p (propagated hl B m v) t) := by
  intro v hl
  have hh := Background.data h hx
  have hr : Range p h.R ip.R_inc 0 ((m.graph 0).lower v) v :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hh.stationary,hh.size.le⟩
  have hn (u : X) : value p (-u) t = -value p u t := by
    simpa only [neg_one_smul,neg_one_mul] using value_smul p (-1) u t
  have hf : regularOn (dx p.f) h.R := h.W.region.fast.partial (1,0,0)
  have hg : regularOn (dx p.g) h.R := h.W.region.slow.partial (1,0,0)
  rw [forcing,hn,value_add hl,value_mulX hl _ _ ht,value_mulX hl _ _ ht,
    react_value hl hg hr ht,react_value hl hf hr ht]
  rfl

lemma wave_equation (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hs : tiny p B.b b x) (hj : 0 < j) (ht : t ∈ Icc 0 stop) (a : ℝ) :
    let v := down p x.2
    let z := propagated ip.rp.fc.fb.hL B m v
    let ξ := arc p j t
    let y := (-μ p j * a) • z
    HasDerivAt (fun r => flux p y (arc p j r) / wave p j)
      ((-zeroParam (dx p.f) (site p m v ξ)/μ p j) * value p y ξ +
        value p (a • gradient p B m v) ξ * zeroParam (dx p.g) (site p m v ξ)) t := by
  intro v z ξ y
  have hl := ip.rp.fc.fb.hL
  have hd : lap p z (forcing hl B m v) := propagated_lap h hx hs
  have he := forcing_value h hx (quarter_mem hl hj ht)
  have hm : μ p j ≠ 0 := pow_ne_zero 2 (wave_pos hl hj).ne'
  apply (along_flux hl (smul_lap hd (-μ p j*a)) j t).congr_deriv
  dsimp only [y,z,ξ,v,hl]
  rw [value_smul,value_smul,value_smul,he]
  field_simp
  ring

end FoldExit.Profiles
