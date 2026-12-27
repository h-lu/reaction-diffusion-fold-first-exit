module

public import Solution.SmoothInput.OpenPatch

@[expose] public section

/-! # Reference quotients with two full exits and the reduced profile subtracted -/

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
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}

def added (p : Model) (m : Family) (a : ℝ) (H n : ℕ) (v : X) (t : ℝ) :=
  (mass p H n 1)⁻¹ •
    (actual 0 m t (flat a,v+wave p H n 1 1) - actual 0 m t (flat a,v))

def reference (hl : 0 < p.L) (B : Box) (m : Family) (a : ℝ) (H n : ℕ) (v : X) (t : ℝ) :=
  added p m a H n v t - profile hl B m a v (some (t*μ p n))

lemma reference_stable (J : Upper.Context h) (hr : B.δ < W.radius) (q : Interval h E')
    (Q : Patch hl B m a δ U) (hH : p.h < H) :
    ∀ᶠ n in atTop, ∀ v ∈ U, avg v = B.b →
      stableAt B.b E' U (reference hl B m a H n) v := by
  filter_upwards [Q.boosted hH,eventually_gt_atTop 0] with n hn hn' v hv hm
  have ht := actual_stable J q (f:=fun u => (flat a,u)) (by fun_prop) (Q.inside _ hv hm)
    (U:=U) (Eventually.of_forall Q.inside) 0
  have ht' := actual_stable J q (f:=fun u => (flat a,u+wave p H n 1 1))
    (by fun_prop) (hn _ hv hm) (U:=U) (Eventually.of_forall hn) 0
  apply stableAt.difference _ (profile_stable hl h hr Q.inside (Q.inside _ hv hm) hn' E')
  apply (ht'.difference ht).scale (d₁:=fun _ => (mass p H n 1)⁻¹) continuousAt_const
    (C:=2*(2*B.b+ip.R_inc+ip.R_inc))
  intro t hu
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((Estimate.norm_le _).trans (Upper.crude_exit h 0 (hn _ hv hm) (q.param hu)))
    ((Estimate.norm_le _).trans (Upper.crude_exit h 0 (Q.inside _ hv hm) (q.param hu))))

def offset (p : Model) (m : Family) (a : ℝ) (H n : ℕ) (v : X) (t : ℝ) :=
  (mass p H n 1)⁻¹ • (actual 0 m t (flat a,v)-actual n m t (flat a,v))

lemma normalized_pair (q : Interval h E') (Q : Patch hl B m a δ U)
    (hH : p.h < H) (hu : v ∈ U) (hm : avg v = B.b) (hf : finiteInput (u,v)) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 E',
      normalized p n m (flat a,v+wave p H n 1 1) t =
        added p m a H n v t + offset p m a H n v t := by
  filter_upwards [Q.boosted hH,pair_omega h.hh hf H 1,eventually_gt_atTop 0]
    with n hn he h₀ t ht
  have hd : data p n (flat a,v+wave p H n 1 1) = data p n (flat a,v) :=
    pair_data (x:=(flat a,v)) (fast:=false) h.hh h₀
  have hs := same_prediction hl q.family ht (hn v hu hm) (Q.inside v hu hm) hd
  simp only [normalized,hs,he,added,offset,← smul_add,sub_add_sub_cancel]

end FoldExit.SmoothInput
