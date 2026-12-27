module

public import Solution.Packets.PacketProduct

public section

/-! # Strong convergence of the lowered products and a uniform L² bound -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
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
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}

lemma product_limit (hl : 0 < p.L) (hj : 0 < j) {N : ι → ℕ} (hn : Tendsto N l₀ atTop)
    {a b c d : ι → ℝ} (ha : Tendsto a l₀ (𝓝 A)) (hb : Tendsto b l₀ (𝓝 A))
    (hc : Tendsto c l₀ (𝓝 C)) (hd : Tendsto d l₀ (𝓝 C)) :
    Tendsto (fun i => lower p 2 (mulX p (packet p (N i) j (a i) (b i))
      (packet p (N i) j (c i) (d i)))) l₀
      (𝓝 ((2*A*C) • lower p 2 (pattern p j))) := by
  have hs (M : ι → ℕ) (hm : ∀ i, N i ≤ M i) :
      Tendsto (fun i => lower p 2 (side p (M i))) l₀ (𝓝 0) :=
    (side_decay hl).comp (tendsto_atTop_mono hm hn)
  have ht := ((((((ha.mul hc).add (hb.mul hd)).smul
    (tendsto_const_nhds (x := lower p 2 (flat 1)))).add
      (((ha.mul hd).add (hb.mul hc)).smul (tendsto_const_nhds (x := lower p 2 (side p j))))).add
        ((ha.mul hc).smul (hs (fun i => 2*N i) (by intro i; omega)))).add
          (((ha.mul hd).add (hb.mul hc)).smul (hs (fun i => N i+(N i+j)) (by intro i; omega)))).add
            ((hb.mul hd).smul (hs (fun i => 2*(N i+j)) (by intro i; omega)))
  simp only [smul_zero,add_zero,← smul_add,show A*C+A*C=2*A*C by ring] at ht
  rw [pattern_split,map_add]
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [packet_product hl hi hj,map_add,map_smul]

lemma product_bound (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) {a b c d : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ C) (hd : |d| ≤ C) :
    ‖lower p 1 (mulX p (packet p n j a b) (packet p n j c d))‖ ≤ 8*A*C := by
  have hf : lower p 1 (flat 1) = flat 1 := by
    ext i
    by_cases hi : i = 0 <;> simp [lower_apply,flat_apply,hi,q,μ]
  have h (k : ℕ) (r : ℝ) : ‖r • lower p 1 (side p k)‖ ≤ |r| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (side_le p k)
  have hp {r s : ℝ} (hr : |r| ≤ A) (hs : |s| ≤ C) : |r*s| ≤ A*C := by
    rw [abs_mul]; exact mul_le_mul hr hs (abs_nonneg _) ((abs_nonneg _).trans hr)
  simp only [packet_product hl hn hj,map_add,map_smul,hf]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (h _ _))) (h _ _))) (h _ _)).trans ?_)
  rw [norm_smul,Spectral.norm_flat,abs_one,mul_one,Real.norm_eq_abs]
  linarith only [abs_add_le (a*c) (b*d),abs_add_le (a*d) (b*c),
    h j (a*d+b*c),hp ha hc,hp hb hd,hp ha hd,hp hb hc]

end FoldExit.Packets
