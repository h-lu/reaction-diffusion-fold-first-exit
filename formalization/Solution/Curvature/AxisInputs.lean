module

public import Solution.Curvature.NormalSlope

@[expose] public section

/-! # Weighted entrance directions and limits within the admissible ball -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}

def elevated (p : Model) (j : ℕ) := q p j ^ (((p.h : ℝ)-1)/2) • axis j

lemma down_elevated (hh : 1 ≤ p.h) (j : ℕ) : down p (elevated p j) = axis j := by
  rw [← downCLM_eq_down hh,elevated]
  ext k
  unfold downCLM
  rw [diagCLM_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst k
    rw [mul_one,inv_mul_cancel₀ (Real.rpow_pos_of_pos (q_pos p j) _).ne']
  simp

def entryRay (p : Model) (b : ℝ) (j : ℕ) (t : ℝ) : Input :=
  (flat (center p b),flat b+t • elevated p j)

lemma entry_down (hh : 1 ≤ p.h) (hj : 0 < j) (b t : ℝ) :
    down p (entryRay p b j t).2 = along b (axis j) t := by
  change down p (flat b+t • elevated p j) = _
  rw [along,← downCLM_eq_down hh,map_add,map_smul,downCLM_eq_down,downCLM_eq_down,
    down_flat hh,down_elevated hh,← QCLM_eq_Q,map_smul,QCLM_eq_Q,axis_Q hj]

lemma entry_ray_near (p : Model) (B : Box) (hj : 0 < j) (hr : 0 ≤ B.r) (hδ : 0 < B.δ) :
    ∀ᶠ t in 𝓝 0, entryRay p B.b j t ∈ ball p B := by
  have hm : avgCLM (elevated p j) = 0 := by
    change avg (elevated p j) = 0
    simp [elevated,avg,axis_apply,hj.ne]
  filter_upwards [(ray_limit (elevated p j)).eventually (Metric.ball_mem_nhds _ hδ)]
    with t ht
  rw [dist_zero_right] at ht
  refine ⟨?_,by simpa [entryRay] using hr,by simpa [entryRay] using ht.le⟩
  change avgCLM (flat B.b+t • elevated p j) = B.b
  rw [map_add,map_smul,hm,smul_zero,add_zero]
  exact avg_flat _

lemma ball_response_eventually (H : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) {x : ι → Input} {x₀ : Input}
    (hi : ∀ᶠ i in l, x i ∈ ball p B) (h₀ : x₀ ∈ ball p B)
    (hx : Tendsto x l (𝓝 x₀)) {v : ι → X} (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => derivative B m (down p (x i).2) (v i)) l
      (𝓝 (derivative B m (down p x₀.2) y)) := by
  classical
  let z := fun i => if x i ∈ ball p B then x i else x₀
  have hh : x =ᶠ[l] z := hi.mono fun i h => (ite_eq_left h).symm
  have hz : ∀ i, z i ∈ ball p B := by intro i; unfold z; split <;> assumption
  exact (ball_response H hr hz h₀ (hx.congr' hh) hv).congr'
    (hh.mono fun i hi => by dsimp only; rw [hi])

end FoldExit.Curvature
