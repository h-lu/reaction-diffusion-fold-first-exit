module

public import Solution.Density.PointwiseIdentity

@[expose] public section

/-! # Consequences of the failure of a witness on any smaller ball -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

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


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


open FoldExit.Separation

def nearMean (b : ℝ) : Filter X := 𝓝[{v : X | avg v = b}] (flat b)

def constantFast (p : Model) (B : Box) (v : X) : Input := (flat (center p B.b), v)

lemma constant_fast_limit (p : Model) (B : Box) :
    Tendsto (constantFast p B) (nearMean B.b) (𝓝 (centerPair p B)) :=
  tendsto_const_nhds.prodMk_nhds (show Tendsto id (nearMean B.b) (𝓝 (flat B.b))
    from nhdsWithin_le_nhds)

lemma nearby (J : Upper.Context h) (hc : 0 < c) :
    ∀ᶠ v in nearMean B.b, constantFast p B v ∈ ball p B ∧ tiny p B.b c (constantFast p B v) := by
  have hr := center_interior p B (lt_min J.fast hc) (lt_min J.slow hc)
  filter_upwards [(constant_fast_limit p B).eventually hr.near,
    (show ∀ᶠ v in nearMean B.b, avg v = B.b from self_mem_nhdsWithin)] with v hv he
  exact Upper.subdata le_rfl le_rfl (hv he).mem

def invisible (hl : 0 < p.L) (B : Box) (m : Family) (φ ψ : Reaction) :=
  ∀ᶠ v in nearMean B.b, reduces hl B m (down p v) φ ψ

lemma vanishing_at (J : Upper.Context h) (hw : B.δ < W.radius)
    (H : Correction.Patch h)
    (hr : a ∈ Ioc 0 (min B.r b)) (hd : δ ∈ Ioc 0 (min B.δ b)) (ha : FoldExit.allowed lam)
    (hn : ∀ j > 0, ∀ x, interiorData p ⟨B.b,B.ρ,a,δ⟩ x →
      ContinuousWithinAt (effective ip.rp.fc.fb.hL m fast d lam j) (ball p ⟨B.b,B.ρ,a,δ⟩) x →
      ¬ visible B m (effective ip.rp.fc.fb.hL m fast d lam) p j x) :
    invisible ip.rp.fc.fb.hL B m (Principal.weight p fast d p.f) (Principal.weight p fast d p.g) := by
  have hb := (nearby J H.pos).mono fun _ hi => hi.1
  have hv := (constant_fast_limit p B).snd_nhds
  have ht := prepare_interior J hb hv hr.1 hd.1
  filter_upwards [ht,nearby J H.pos,nearby J h.near.pos] with v hi hp hq
  apply reduce_patterns H hw hp.1 hp.2 hq.2
  intro j hj
  let y := prepare p B m (constantFast p B v)
  have hh := Upper.subdata hr.2 hd.2 hi.1.mem
  have hf := hi.2.formula J hh.1 hh.2 ha fast d j
  have he := hn j hj y hi.1 (hi.2.continuous J hr.2 hd.2 hi.1.mem ha fast d j)
  unfold visible at he
  rw [not_not] at he
  change clock B m (down p y.2) (effective ip.rp.fc.fb.hL m fast d lam j y) = 0 at he
  rw [hf,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem invisible_of_failure (J : Upper.Context h) (hw : B.δ < W.radius)
    (hn : ¬ PositiveIndex.Witness h d fast) :
    invisible ip.rp.fc.fb.hL B m (Principal.weight p fast d p.f) (Principal.weight p fast d p.g) := by
  obtain ⟨H⟩ := Correction.patch_exists J
  unfold PositiveIndex.Witness at hn
  push Not at hn
  obtain ⟨a,hr,δ,hd,lam,ha,hf⟩ := hn
  apply vanishing_at J hw H hr hd ha
  exact fun j hj x hx hc hv => hf ⟨j,hj,x,hx,hc,hv⟩

end FoldExit.Density
