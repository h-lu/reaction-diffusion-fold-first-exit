module

public import Solution.SmoothInput.PairNormalization

@[expose] public section

/-! # Lifting a relative open set to a neighborhood of a polynomial -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}

def arena (p : Model) (b : ℝ) (U : Set X) : Set ↥(space p b) := {z | z.val 0 ∈ U}

lemma arena_open (p : Model) (b : ℝ) (hu : IsOpen U) : IsOpen (arena p b U) :=
  hu.preimage ((continuous_apply 0).comp continuous_subtype_val)

lemma arena_baire (p : Model) (b : ℝ) (hu : IsOpen U) : BaireSpace ↥(arena p b U) := by
  let : CompleteSpace ↥(space p b) :=
    completeSpace_coe_iff_isComplete.mpr (space_closed p b).isComplete
  exact (arena_open p b hu).baireSpace

lemma arena_nonempty (p : Model) (hf : finiteInput (u,v)) (hm : avg v = b) (hv : v ∈ U) :
    Nonempty ↥(arena p b U) := by
  refine ⟨⟨⟨_,lift_mem (finite_smooth p hf) hm⟩,?_⟩⟩
  change lift p v 0 ∈ U
  rwa [lift_base]

abbrev point (z : ↥(arena p b U)) := z.val.val 0

lemma point_continuous (p : Model) (b : ℝ) (U : Set X) :
    Continuous (point (p:=p) (b:=b) (U:=U)) :=
  (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma polynomial_patch (hu : IsOpen U) {V : Set ↥(arena p b U)}
    (hv : IsOpen V) (hn : V.Nonempty) (a : ℝ) :
    ∃ z ∈ space p b, finiteInput (flat a,z 0) ∧ z 0 ∈ U ∧
      ∃ P ∈ 𝓝 z, ∀ y ∈ P, y ∈ space p b → ∃ u ∈ V, point u = y 0 := by
  obtain ⟨V',hv',rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨P,hp,he⟩ := isOpen_induced_iff.mp ((arena_open p b hu).inter hv')
  obtain ⟨x,hx⟩ := hn
  have hx' : x.val.val ∈ P := show x.val ∈ Subtype.val ⁻¹' P by
    rw [he]; exact ⟨x.property,hx⟩
  obtain ⟨z,hz,hz',hf⟩ := polynomial_near x.val.property a (hp.mem_nhds hx')
  have hi (y : Tower) (hy : y ∈ P) (hy' : y ∈ space p b) :
      (⟨y,hy'⟩ : ↥(space p b)) ∈ arena p b U ∩ V' := by
    rw [← he]; exact hy
  refine ⟨z,hz',hf,(hi z hz hz').1,P,hp.mem_nhds hz,?_⟩
  intro y hy hy'
  exact ⟨⟨⟨y,hy'⟩,(hi y hy hy').1⟩,(hi y hy hy').2,rfl⟩

end FoldExit.SmoothInput
