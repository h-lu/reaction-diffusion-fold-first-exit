module

public import Solution.Separation.OmittedPair

@[expose] public section

/-! # Polynomial backgrounds inside the fixed-mean entrance ball -/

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

def interiorData (p : Model) (B : Box) (x : Input) :=
  avg x.2 = B.b ∧ ‖x.1-flat (center p B.b)‖ < B.r ∧ ‖x.2-flat B.b‖ < B.δ

lemma interiorData.mem (hx : interiorData p B x) : x ∈ ball p B :=
  ⟨hx.1,hx.2.1.le,hx.2.2.le⟩

lemma interiorData.near (hx : interiorData p B x) :
    ∀ᶠ y in 𝓝 x, avg y.2 = B.b → interiorData p B y := by
  have hu : Continuous (fun z : Input => ‖z.1-flat (center p B.b)‖) := by fun_prop
  have hv : Continuous (fun z : Input => ‖z.2-flat B.b‖) := by fun_prop
  filter_upwards [hu.continuousAt.eventually (gt_mem_nhds hx.2.1),
    hv.continuousAt.eventually (gt_mem_nhds hx.2.2)] with y hy hz he
  exact ⟨he,hy,hz⟩

def finiteInput (x : Input) :=
  ∃ k : ℕ, ∀ j ≥ k, x.1 j = 0 ∧ x.2 j = 0

lemma finite_near (hx : interiorData p B x) {P : Set Input} (hp : P ∈ 𝓝 x) :
    ∃ y ∈ P, interiorData p B y ∧ finiteInput y := by
  have ht := (tendsto_proj x.1).prodMk_nhds (tendsto_proj x.2)
  obtain ⟨n,hn,hy,hv⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (eventually_mem_set.mpr hp)).and (ht.eventually hx.near))).exists
  refine ⟨_,hy,hv ((avg_project n x.2).trans hx.1),n,?_⟩
  intro j hj
  simp [proj_apply,hn.ne',not_lt.mpr hj]

variable {P : Set Input}

def patch (p : Model) (B : Box) (P : Set Input) : Set ↥(ball p B) :=
  {x | x.val ∈ P ∧ interiorData p B x.val}

lemma patch_open (hp : IsOpen P) : IsOpen (patch p B P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : Tendsto (Subtype.val : ↥(ball p B) → Input) (𝓝 x) (𝓝 x.val) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht (hp.mem_nhds hx.1),ht.eventually hx.2.near] with y hy hv
  exact ⟨hy,hv y.property.1⟩

lemma nearby_pair (hh : 1 ≤ p.h) (hn : 0 < n) (hj : j ≤ n) (ha : 0 < α)
    (hδ : 2*Real.sqrt (4^p.h)*α < δ) :
    addPair p fast p.h n j α x ∈ Metric.ball x δ ∧
      data p n (addPair p fast p.h n j α x) = data p n x := by
  have hw := (wave_bound (p:=p) le_rfl hj ha.le).trans_lt hδ
  refine ⟨?_,pair_data hh hn⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  cases fast <;> simp [addPair,dist_eq_norm,hw]

end FoldExit.Separation
