module

public import Solution.SmoothInput.DenseTests

@[expose] public section

/-! # A smooth input and one strictly increasing sequence for uniform comparisons -/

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

structure Selected (p : Model) (E : ℝ) (F R : ℕ → X → ℝ → Exit)
    (v : X) (N φ : ℕ → ℕ) (e : ℕ → ℝ) : Prop where
  increase : StrictMono N
  ranks : ∀ k, 0 < N k ∧ 0 < energy p (N k) v
  reference : Tendsto φ atTop atTop
  tolerance : Tendsto e atTop (𝓝 0)
  accuracy : ∀ k, close E (F (N k) v) (R (φ k) v) (e k)

theorem Tests.select (A : Tests p b E U F R) (hf : finiteInput (u,v)) (hm : avg v = b)
    (hv : v ∈ U) :
    ∃ w ∈ U, avg w = b ∧ smooth p w ∧ ∃ N φ e, Selected p E F R w N φ e := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let : Nonempty ↥(arena p b U) := arena_nonempty p hf hm hv
  let : BaireSpace ↥(arena p b U) := arena_baire p b A.area
  let O := fun k => interior {u : ↥(arena p b U) | tested p E F R k (d k) (point u)}
  have ho : Dense (⋂ k, O k) :=
    dense_iInter_of_isOpen_nat (fun _ => isOpen_interior)
      (fun k => A.dense k (show 0 < d k by unfold d; positivity))
  obtain ⟨x,hx⟩ := ho.nonempty
  have ht : ∀ k, tested p E F R k (d k) (point x) :=
    fun k => interior_subset (mem_iInter.mp hx k)
  unfold tested at ht
  choose N hN h₁ he φ hφ hc using ht
  obtain ⟨ψ,hψ,hm'⟩ := strictMono_subseq_of_id_le hN
  have hp := hψ.tendsto_atTop
  exact ⟨point x,x.property,x.val.property.1,space_summable x.val.property,
    N ∘ ψ,φ ∘ ψ,d ∘ ψ,hm',fun k => ⟨h₁ _,he _⟩,
    (tendsto_atTop_mono hφ tendsto_id).comp hp,hd.comp hp,fun k => hc _⟩

end FoldExit.SmoothInput
