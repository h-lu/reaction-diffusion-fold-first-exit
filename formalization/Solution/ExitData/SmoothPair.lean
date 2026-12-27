module

public import Solution.ExitData.MixedComparison

@[expose] public section

/-! # Comparison with a spatially regular full field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}

structure SmoothPair (p : Model) (s : ι → ℝ) (u v : ι → X) : Prop where
  pair : paired s u v
  full : regularFamily p v

lemma SmoothPair.congr (hv : SmoothPair p s₀ V₁ V₂)
    (hl : ∀ i, V₁ i = Y₁ i) (hr : ∀ i, V₂ i = Y₂ i) :
    SmoothPair p s₀ Y₁ Y₂ := by rwa [← funext hl,← funext hr]

lemma SmoothPair.smul (hv : SmoothPair p s₀ V₁ V₂) (hc : paired s₀ c₁ c₂) :
    SmoothPair p s₀ (fun i => c₁ i • V₁ i) (fun i => c₂ i • V₂ i) :=
  ⟨hc.smul hv.pair,hv.full.smul hc⟩

lemma SmoothPair.add (hv : SmoothPair p s₀ V₁ V₂) (hy : SmoothPair p s₀ Y₁ Y₂) :
    SmoothPair p s₀ (fun i => V₁ i+Y₁ i) (fun i => V₂ i+Y₂ i) :=
  ⟨hv.pair.add hy.pair,hv.full.add hy.full⟩

lemma SmoothPair.sub (hv : SmoothPair p s₀ V₁ V₂) (hy : SmoothPair p s₀ Y₁ Y₂) :
    SmoothPair p s₀ (fun i => V₁ i-Y₁ i) (fun i => V₂ i-Y₂ i) := by
  refine ⟨hv.pair.sub hy.pair,?_⟩
  intro j
  obtain ⟨A,hA,ha⟩ := hv.full j
  obtain ⟨C,hC,hc⟩ := hy.full j
  exact ⟨A+C,by linarith,fun i => sob_sub (ha i) (hc i)⟩

lemma SmoothPair.avg (hv : SmoothPair p s₀ V₁ V₂) :
    paired s₀ (fun i => FoldExit.avg (V₁ i)) (fun i => FoldExit.avg (V₂ i)) := by
  obtain ⟨C,hC,hb⟩ := hv.pair
  exact ⟨C,hC,fun i => ⟨(average_le _).trans (hb i).1,(average_le _).trans (hb i).2.1,
    (average_le (V₁ i-V₂ i)).trans (hb i).2.2⟩⟩

lemma repeat_pair (hs : ∀ i, 0 ≤ s₀ i) (hv : regularFamily p V₂) :
    SmoothPair p s₀ V₂ V₂ := by
  obtain ⟨A,hA,ha⟩ := hv 0
  refine ⟨⟨A,one_pos.trans_le hA,fun i => ⟨(ha i).norm,(ha i).norm,?_⟩⟩,hv⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (zero_le_one.trans hA) (hs i)

lemma SmoothPair.project (hv : SmoothPair p s₀ V₁ V₂) (hf : CoeffError.floor p rank s₀ l) :
    SmoothPair p s₀ (fun i => proj (rank i) (V₁ i)) V₂ := by
  obtain ⟨A,hA,ha⟩ := hv.full (0+2*l)
  obtain ⟨C,hC,hb⟩ := hv.pair
  refine ⟨pair_of hC (fun i => ⟨(sob_proj ((sob_zero (p := p)).mpr (hb i).1) _).norm,(hb i).2.1⟩)
    (add_pos hC (one_pos.trans_le hA)) ?_,hv.full⟩
  intro i
  rw [add_mul]
  have ht := (gain_tail (ha i) (rank i)).norm
  rw [div_eq_mul_one_div] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (proj (rank i) (V₂ i)) _).trans (add_le_add ?_ ?_)
  · rw [← projCLM_eq_proj,← projCLM_eq_proj,← map_sub,projCLM_eq_proj]
    exact (sob_proj ((sob_zero (p := p)).mpr (hb i).2.2) _).norm
  rw [norm_sub_rev]
  exact ht.trans (mul_le_mul_of_nonneg_left (hf i) (zero_le_one.trans hA))

lemma SmoothPair.product (hv : SmoothPair p s₀ V₁ V₂) (hy : SmoothPair p s₀ Y₁ Y₂)
    (hL : 0 < p.L) :
    SmoothPair p s₀ (fun i => specMul p (V₁ i) (Y₁ i)) (fun i => specMul p (V₂ i) (Y₂ i)) := by
  constructor
  · obtain ⟨A,hA,ha⟩ := hv.pair
    obtain ⟨C,hC,hb⟩ := hy.pair
    have := cost_pos p 0
    have ht (i) := strong_product (Convolution.controls.of_sob ((sob_zero (p := p)).mpr
      (ha i).1)) hL (sob_zero.mpr (hb i).1)
    refine pair_of (by positivity : 0 < cost p 0*A*C) (fun i => ⟨(ht i).norm,
      (strong_product (Convolution.controls.of_sob (sob_zero.mpr (ha i).2.1)) hL
        (sob_zero.mpr (hb i).2.1)).norm⟩) (by positivity : 0 < 2*(cost p 0*A*C)) ?_
    intro i
    have h₁ := strong_product (Convolution.controls.of_sob (sob_zero.mpr (ha i).1)) hL
      (sob_zero.mpr (hb i).2.2)
    have h₂ := strong_product (Convolution.controls.of_sob (sob_zero.mpr (ha i).2.2)) hL
      (sob_zero.mpr (hb i).2.1)
    rw [product_difference hL]
    exact (sob_add h₁ h₂).norm.trans_eq (by ring)
  apply regular_of
  intro j
  obtain ⟨A,hA,ha⟩ := hv.full j
  obtain ⟨C,hC,hc⟩ := hy.full j
  exact ⟨_,mul_pos (mul_pos (cost_pos p j) (one_pos.trans_le hA)) (one_pos.trans_le hC),
    fun i => strong_product (Convolution.controls.of_sob (ha i)) hL (hc i)⟩

end FoldExit.ExitData
