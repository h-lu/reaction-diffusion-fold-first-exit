module

public import Solution.Boundary.ScaledParameters

@[expose] public section

/-! # Two-parameter families with independent limiting density traces -/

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

def realizesTrace (p : Model) (B : Box) (φ ψ : Reaction) (a c : ℝ) :=
  ∃ A C : Params → ℝ, Tendsto A sweep (𝓝 a) ∧ Tendsto C sweep (𝓝 c) ∧
    ∀ᶠ y in sweep, constrained p φ ψ (target p B (request y).1) (A y) (C y)

lemma Frame.realizes (F : Frame ip B m a c) (ha : admissible p)
    (J : Upper.Context h) (hw : B.δ < W.radius)
    (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hi : invisible ip.rp.fc.fb.hL B m φ ψ) : realizesTrace p B φ ψ a c := by
  obtain ⟨ds,hd,hs,he⟩ := F.paths J W
  obtain ⟨M,hM,hm⟩ := F.bounded h.hh
  have hv := F.path_limit hd
  have hh := trace_limit ha J hw hv (F.path_scaled h.hh hs) hM (hd.eventually hm)
    F.last.response F.last.curvature
  let e := atLeft ip.rp.fc.fb.hL
  have h₁ := (e.continuous.tendsto _).comp hh.1
  have h₂ := (e.continuous.tendsto _).comp hh.2.1
  have ht : e F.last.field = a ∧ e F.last.secondA = c := (F.values 0).2.2.2
  rw [ht.1] at h₁
  rw [ht.2] at h₂
  refine ⟨_,_,h₁,h₂,?_⟩
  filter_upwards [hv.eventually hi,hv.eventually (nearby J h.near.pos),hh.2.2,he]
    with y hy hx hl hy'
  have h₃ := ball_constraint h hx.1 hx.2 hf hg hy (F.lap h.hh (ds y))
    (F.values (ds y)).2.2.1 hl
  change constrained p φ ψ _ (e (ratio y • _)) (e (ratio y • _))
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← F.hits h.hh hy']
  exact h₃.scale _

lemma realizesTrace.vanish (ha : realizesTrace p B φ ψ 1 0) (hc : realizesTrace p B φ ψ 0 1) :
    ∀ᶠ y in sweep, ψ (target p B (request y).1) = 0 := by
  obtain ⟨a,c,ha,hc',h₁⟩ := ha
  obtain ⟨b,d,hb,hd,h₂⟩ := hc
  have ht := (ha.mul hd).sub (hb.mul hc')
  filter_upwards [h₁,h₂,ht.eventually (eventually_ne_nhds (show (1:ℝ)*1-0*0 ≠ 0 by norm_num))] with y hy hz hne
  exact hy.separate hz hne

lemma sweep_neighborhood {P : Plane → Prop} (he : ∀ᶠ y in sweep, P (request y).1) :
    ∀ᶠ x in 𝓝 (0:Plane), P x := by
  obtain ⟨u,hu,v,hv,hw⟩ := eventually_prod_iff.mp he
  obtain ⟨s,hs,hpos⟩ := (hv.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have hc : Continuous (fun x : Plane => s⁻¹ • x) := by fun_prop
  have ht := hc.tendsto 0
  rw [smul_zero] at ht
  filter_upwards [ht.eventually hu] with x hx
  simpa only [request,smul_inv_smul₀ hpos.ne'] using hw hx hs

theorem slow_vanishes (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hi : invisible ip.rp.fc.fb.hL B m φ ψ) :
    ∀ᶠ x : Plane in 𝓝 (center p B.b,B.b), ψ (x.1,x.2,0) = 0 := by
  obtain ⟨F⟩ := frame_exists h W hy 1 0
  obtain ⟨G⟩ := frame_exists h W hy 0 1
  have he := (F.realizes ha J hw hf hg hi).vanish (G.realizes ha J hw hf hg hi)
  have ht := sweep_neighborhood (P:=fun x => ψ (target p B x) = 0) he
  have hc : Tendsto (fun x : Plane => x - (center p B.b,B.b))
      (𝓝 (center p B.b,B.b)) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun x : Plane => x) (𝓝 (center p B.b,B.b)) (𝓝 (center p B.b,B.b)) from tendsto_id).sub_const
      (center p B.b,B.b)
  filter_upwards [hc.eventually ht] with x hx
  simpa only [target,Prod.fst_sub,Prod.snd_sub,add_sub_cancel] using hx

end FoldExit.Boundary
