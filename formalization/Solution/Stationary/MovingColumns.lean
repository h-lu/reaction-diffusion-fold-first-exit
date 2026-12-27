module

public import Solution.Stationary.FrozenDamping

@[expose] public section

/-! # Convergence of translated coefficients and a uniform observation bound -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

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


def Tracks (p : Model) (m : Family) (lam : Option ℝ) (ys : ℕ → Input) (ss : ℕ → ℝ)
    (x : Input) (s : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (ts : ℕ → ℝ) (t : ℝ), Tendsto N atTop atTop → Tendsto ts atTop (𝓝 t) →
    Tendsto (fun i => translated p m (ys (N i)) lam (ss (N i)) (ts i)) atTop
      (𝓝 (translated p m x lam s t))

lemma fixed.tracks (hx : fixed p m x) (J : Upper.Context h) (hb : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 < s) (hy : Tendsto ys atTop (𝓝 x))
    (hm : ∀ᶠ i in atTop, ys i ∈ ball p B) :
    Tracks p m lam ys (fun _ => s) x s := by
  intro N ts t hn _
  rw [hx.translate J hb ha hs.le]
  exact hx.limit J hb ha hs.le (hy.comp hn) (hn.eventually hm) ts

lemma tracks_time (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 < s) (hs' : Tendsto ss atTop (𝓝 s)) :
    Tracks p m lam (fun _ => x) ss x s := by
  intro N ts t hn ht
  have hh := data h hx
  have hu := ht.max (tendsto_const_nhds (x:=(0:ℝ)))
  have hv := (hs'.comp hn).eventually (lt_mem_nhds hs)
  cases lam with
  | none => exact (hh.translated_cont ha hs.le).tendsto t |>.comp ht
  | some a =>
    simp only [translated]
    split
    · exact tendsto_const_nhds
    have hp := add_nonneg (div_nonneg hs.le ha) (le_max_right t 0)
    exact (hh.cont _ hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((hs'.comp hn).div_const a).add hu,hv.mono fun _ hi =>
        add_nonneg (div_nonneg (le_of_lt hi) ha) (le_max_right _ _)⟩)

lemma observe_bound (h : Setup ip B m E b θ I) :
    ∃ K, ∀ {x lam s}, x ∈ ball p B → FoldExit.allowed lam → 0 < s →
      Observer K (observer ip.rp.fc.fb.hL m x lam s) := by
  obtain ⟨A,hA,hb⟩ := composition_bound h.W.region (h.W.region.slow.partial (1,0,0))
  let L := mulXCLM p ip.rp.fc.fb.hL
  refine ⟨‖L‖ * A,?_⟩
  intro x lam s hx ha hs
  refine ⟨by positivity,((paths_cont h hx ha hs).2.comp continuous_fst).clm_apply continuous_snd,?_⟩
  intro t w
  have he := hb ((data h hx).range h.W.region ha hs.le t)
  rw [observer,Columns.third,ContinuousLinearMap.comp_apply,QCLM_eq_Q]
  refine (norm_Q_le _).trans ?_
  exact Relaxation.product_size ip.rp.fc.fb.hL he (le_refl ‖w‖)

lemma Tracks.react_limit (H : Tracks p m lam ys ss x s)
    (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 < s) (hy : Tendsto ys atTop (𝓝 x))
    (hf : regularOn φ h.R) {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun i => react p φ 0 (translated p m (ys (N i)) lam (ss (N i)) (ts i))
      (down p (ys (N i)).2)) atTop
      (𝓝 (react p φ 0 (translated p m x lam s t) (down p x.2))) :=
  react_tendsto ip.rp.fc.fb.hL hf ((data h hx).range h.W.region ha hs.le t)
    tendsto_const_nhds (H N ts t hn ht) ((Sampling.down_limit h.hh hy.snd_nhds).comp hn)

lemma Tracks.columns_limit (H : Tracks p m lam ys ss x s)
    (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ha : FoldExit.allowed lam)
    (hs : 0 < s) (hy : Tendsto ys atTop (𝓝 x)) :
    LocalLimit (fun i => potential ip.rp.fc.fb.hL m (ys i) lam (ss i))
      (potential ip.rp.fc.fb.hL m x lam s) ∧
    Tests (fun i => observer ip.rp.fc.fb.hL m (ys i) lam (ss i))
      (observer ip.rp.fc.fb.hL m x lam s) := by
  have hm := (mulXCLM p ip.rp.fc.fb.hL).continuous
  refine ⟨local_of_sequences (paths_cont h hx ha hs).1 ?_,?_⟩
  · intro N ts t hn _ ht
    exact (hm.tendsto _).comp (H.react_limit h hx ha hs hy (h.W.region.fast.partial (1,0,0)) hn ht)
  intro t _ v ξ hξ
  have hw : Continuous (fun A : X →L[ℝ] X => QCLM.comp A) := by fun_prop
  exact Memory.apply_limit ((hw.tendsto _).comp ((hm.tendsto _).comp
    (H.react_limit h hx ha hs hy (h.W.region.slow.partial (1,0,0)) tendsto_id
      (tendsto_const_nhds (x:=t))))) hξ

end FoldExit.Stationary
