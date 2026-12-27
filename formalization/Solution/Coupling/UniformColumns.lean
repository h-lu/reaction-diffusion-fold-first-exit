module

public import Solution.Coupling.FieldColumns

public section

/-! # Uniform bounds on the background at arbitrary dual order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}

lemma uniform_columns (hR : Smoothing.Region ip δ) (k : ℕ) (hA : 0 ≤ A) (γ : ℝ) :
    ∃ L > (0:ℝ), ∀ {ε : ℝ} {u v : X}, Range p δ ip.R_inc ε u v →
      Fields p k u v A → controls p 0 ((columns p ε u v).fu - flat (-γ)) (γ/2) →
      Controlled p k γ L (columns p ε u v) := by
  have hl := ip.rp.fc.fb.hL
  have hc := ip.hR_inc_pos.le
  obtain ⟨a,ha,h₁⟩ := tame_reaction hl (hR.fast.partial (1,0,0)) k hc hR.cover
  obtain ⟨b,hb,h₂⟩ := tame_reaction hl (hR.fast.partial (0,1,0)) k hc hR.cover
  obtain ⟨c,hc',h₃⟩ := tame_reaction hl (hR.slow.partial (1,0,0)) k hc hR.cover
  obtain ⟨d,hd,h₄⟩ := tame_reaction hl (hR.slow.partial (0,1,0)) k hc hR.cover
  have hk := cost_pos p k
  let L := max (a*(1+A)+|-γ|) (max (b*(1+A)) (max (c*(1+A)) (d*(1+A))))
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨cost p k*L,mul_pos hk hpos,?_⟩
  intro ε u v hs hw h0
  have bound {z : X} {M : ℝ} (hz : Sob p k z M) (hm : M ≤ L) : controls p k z (cost p k*L) :=
    controls.of_sob (hz.mono hm)
  exact ⟨⟨h0,bound (sob_sub (h₁ hs.small hs.fast hs.slow hw.fast hw.slow)
      (sob_flat p k (-γ))) (le_max_left _ _)⟩,
    bound (h₂ hs.small hs.fast hs.slow hw.fast hw.slow) (le_max_of_le_right (le_max_left _ _)),
    bound (h₃ hs.small hs.fast hs.slow hw.fast hw.slow)
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    bound (h₄ hs.small hs.fast hs.slow hw.fast hw.slow)
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

lemma actual_small (H : Motion h x y ε T) (ht : t ∈ Icc 0 T) :
    controls p 0 ((actual p ε (m.run 0 ε x) t).fu - flat (-dissipation p B.b))
      (dissipation p B.b/2) := by
  let H' : Motion h x x ε T :=
    ⟨H.base,H.base,H.localBase,H.localBase,H.param,H.small,H.unit,H.time,H.width⟩
  have hh := Correction.control_drop (H'.matrix ht).fu (Nat.zero_le _)
  rw [LocalFlow.coeff,Kick.repeated] at hh
  exact hh

lemma actual_control (P : Base h x j α fast) (k : ℕ) :
    ∃ L > (0:ℝ), ∀ {ε T : ℝ} {y : Input}, Motion h x y ε T →
      ∀ t ∈ Icc 0 T, Controlled p k (dissipation p B.b) L (actual p ε (m.run 0 ε x) t) := by
  obtain ⟨A,ha,hA⟩ := SmoothInput.smooth_trajectories h P.member P.regular k
  obtain ⟨L,hl,hL⟩ := uniform_columns h.W.region k ha.le (dissipation p B.b)
  refine ⟨L,hl,?_⟩
  intro ε T y H t ht
  exact hL (H.pair ht).data.start (hA 0 ε H.param t ⟨ht.1,ht.2.trans H.live.1⟩).fields
    (actual_small H ht)

end FoldExit.Coupling
