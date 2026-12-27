module

public import Solution.Positive.ActualSecant

public section

/-! # Uniform convergence of the two-point operator on the moving common interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

lemma Approach.fixed (P : Approach J x a A ys e) : Approach J x a A (fun _ => x) e :=
  ⟨P.model,P.base,P.limit,P.parameters,tendsto_const_nhds,P.data.mono fun _ hi => ⟨hi.1,P.base⟩⟩

lemma Approach.common (P : Approach J x a A ys e) :
    Tendsto (fun i => commonEnd m x (ys i) (e i)) atTop (𝓝 (m.run 0 a x).t) := by
  have ht := P.fixed.time.min P.time
  rw [min_self] at ht
  exact ht

lemma Approach.operator (P : Approach J x a A ys e) (hl : 0 < p.L) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc 0 (commonEnd m x (ys i) (e i)),
      ‖secantOp hl m x (ys i) (e i) s - coefficient hl a (m.run 0 a x) s‖ ≤ δ := by
  let r := m.run 0 a x
  let z : ℝ → ℝ × Input × Input := fun s => (a,stoppedState r s,stoppedState r s)
  have hm := run_mild h P.base P.limit.param
  have hc : ContinuousOn (stoppedState r) (Icc 0 (r.t+1)) :=
    (stopped_cont hm.time hm.cont).mono Icc_subset_Ici_self
  have hz : ContinuousOn z (Icc 0 (r.t+1)) := continuousOn_const.prodMk (hc.prodMk hc)
  let f : ℝ × Input × Input → Input →L[ℝ] Input := fun t => op hl t.1 t.2.1 t.2.2
  have hu := (isCompact_Icc.image_of_continuousOn hz).uniformContinuousAt_of_continuousAt f
    (fun _ _ => (op_continuous hl).continuousAt) (Metric.dist_mem_uniformity hd)
  obtain ⟨d,hd',hh⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨q,hq,hb⟩ := P.full
  obtain ⟨q',hq',hb'⟩ := P.fixed.full
  filter_upwards [hb,hb',hq.eventually (gt_mem_nhds hd'),hq'.eventually (gt_mem_nhds hd'),
    Metric.tendsto_nhds.mp P.parameters d hd',P.common.eventually (gt_mem_nhds (lt_add_one r.t))]
    with i hi hi' hk hk' he ht s hs
  have h₀ := le_min_iff.mp hs.2
  let y := (e i,state (m.run 0 (e i) x) s,state (orbitRun m ys e i) s)
  have hy : dist (z s) y < d := by
    rw [dist_comm]
    simp only [y,z,Prod.dist_eq]
    exact max_lt he (max_lt (by simp only [dist_eq_norm]; exact (hi' s ⟨hs.1,h₀.1⟩).trans_lt hk')
      (by simp only [dist_eq_norm]; exact (hi s ⟨hs.1,h₀.2⟩).trans_lt hk))
  rw [← dist_eq_norm,dist_comm]
  exact (hh (a:=(z s,y)) hy ⟨s,⟨hs.1,hs.2.trans ht.le⟩,rfl⟩).le

end FoldExit.Positive
