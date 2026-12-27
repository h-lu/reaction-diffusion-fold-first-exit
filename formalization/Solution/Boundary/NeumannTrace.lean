module

public import Solution.Density.StrongLimit

@[expose] public section

/-! # Neumann endpoint values and the second spatial trace -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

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

def edge (p : Model) := -(p.L / 2)

lemma edge_mem (hl : 0 < p.L) : edge p ∈ domK p :=
  ⟨le_rfl,neg_le_self (by positivity)⟩

def atLeft (hl : 0 < p.L) : X →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (M:=ℝ) (⟨edge p,edge_mem hl⟩ : domK p)).comp (valueCLM p hl)

lemma atLeft_apply (hl : 0 < p.L) (w : X) : atLeft hl w = value p w (edge p) := rfl

def laplace (p : Model) (u : X) := bundle fun j => -μ p j * u j

lemma lap_unique (hu : lap p u v) : laplace p u = v := by
  have he : (fun j => -μ p j * u j) = (v : ℕ → ℝ) := funext fun j => (hu j).symm
  unfold laplace
  rw [he]
  ext j
  exact bundle_apply_of_mem (lp.memℓp v) j

lemma lap_of_sob (hu : Sob p 2 u C) : lap p u (laplace p u) := by
  obtain ⟨y,_,rfl⟩ := sob_range hu
  rw [lower_two]
  have hh : lap p (invQCLM p y) (invQCLM p y-y) := by
    intro j
    rw [lp.coeFn_sub,Pi.sub_apply,invQCLM_apply]
    have hq := q_pos p j
    field_simp
    unfold q
    ring
  rw [lap_unique hh]
  exact hh

lemma lap_scale (hu : lap p u v) (a : ℝ) :
    laplace p (a • u) = a • v := by
  apply lap_unique
  intro j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hu j]
  ring

lemma laplace_limit (hl : 0 < p.L) (hc : ∀ j, Tendsto (fun i => vs i j) l (𝓝 (u j)))
    (hb : ∀ᶠ i in l, Sob p 4 (vs i) C) (hu : lap p u u') :
    Tendsto (fun i => laplace p (vs i)) l (𝓝 u') := by
  refine coordinate_strong hl ?_ (hb.mono fun i hi =>
    lap_estimate (j:=2) hi (lap_of_sob (hi.drop (by decide))))
  intro j
  rw [hu j]
  exact ((hc j).const_mul _).congr' (hb.mono fun i hi =>
    (lap_of_sob (hi.drop (by decide)) j).symm)

lemma trace_limit (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b))
    (hd : Tendsto (fun i => r i • (down p (vs i) - flat B.b)) l (𝓝 w))
    (hA : 0 ≤ A) (hi : ∀ᶠ i in l, Smoothing.atInput p 6 (constantFast p B (vs i)) A)
    (he : ∀ j, u j = symbol ip B m j * Q w j) (hu : lap p u u') :
    let g := fun i => gradient p B m (down p (vs i))
    Tendsto (fun i => r i • g i) l (𝓝 u) ∧
    Tendsto (fun i => r i • laplace p (g i)) l (𝓝 u') ∧
    ∀ᶠ i in l, lap p (g i) (laplace p (g i)) := by
  intro g
  have hl := ip.rp.fc.fb.hL
  obtain ⟨C,_,hb⟩ := scaled_sob (k:=4) ha J hw hv hd hA hi
  have hh : ∀ j, Tendsto (fun i => (r i • g i) j) l (𝓝 (u j)) :=
    fun j => by rw [he j]; exact coordinate_limit ha J hw hv hd j
  have hs : ∀ᶠ i in l, lap p (g i) (laplace p (g i)) := by
    have hz := (down_limit h.hh hv).sub_const (flat B.b)
    rw [sub_self] at hz
    have ht : Tendsto (fun i => (1:ℝ) • (down p (vs i) - flat B.b)) l (𝓝 (0:X)) := by simpa
    obtain ⟨D,_,hd⟩ := scaled_sob (k:=4) ha J hw hv ht hA hi
    simp only [one_smul] at hd
    exact hd.mono fun _ hi => lap_of_sob (hi.drop (by decide))
  exact ⟨coordinate_strong hl hh (hb.mono fun _ hi => hi.drop (by decide)),
    (laplace_limit hl hh hb hu).congr' (hs.mono fun i hi => lap_scale hi (r i)),hs⟩

end FoldExit.Boundary
