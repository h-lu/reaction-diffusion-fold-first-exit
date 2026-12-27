module

public import Solution.Boundary.ModalDecay

@[expose] public section

/-! # Independence of the five scalar boundary measurements -/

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

variable {a₁ a₂ a₃ a₄ a₅ : ℝ}

lemma independent_rows (W : Sensitivity.Domain ip B m) (hb : 0 < B.b)
    (hy : dy p.f (state p B) ≠ 0)
    (he : ∀ j > 0, a₁ * rootSymbol p B j + a₂ - a₃ * μ p j +
      a₄ * symbol ip B m j - a₅ * (μ p j * symbol ip B m j) = 0) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 ∧ a₅ = 0 := by
  have hl := ip.rp.fc.fb.hL
  obtain ⟨hu,hv⟩ := root_limits hl B
  have h₀ := symbol_decay W hb 0
  have h₁ := symbol_decay W hb 1
  have h₂ := symbol_decay W hb 2
  simp only [pow_zero,one_mul] at h₀
  simp only [pow_one] at h₁
  have ht := (((hu.const_mul a₁).add_const a₂).add (h₀.const_mul a₄)).sub (h₁.const_mul a₅)
  simp only [mul_zero,zero_add,add_zero,sub_zero] at ht
  obtain ⟨rfl,rfl⟩ := linear_limit (c:=a₃) hl (ht.congr' ((eventually_gt_atTop 0).mono
    fun j hj => by linear_combination he j hj))
  have ht' := ((hv.const_mul a₁).add (h₁.const_mul a₄)).sub (h₂.const_mul a₅)
  simp only [mul_zero,add_zero,sub_zero] at ht'
  have ha : a₁ * dy p.f (state p B) = 0 := by
    apply tendsto_nhds_unique ht'
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun j hj => ?_)
    linear_combination -μ p j * he j hj
  have ha' := (mul_eq_zero.mp ha).resolve_right hy
  subst a₁
  have h₃ : Tendsto (fun j => a₅ * μ p j) atTop (𝓝 a₄) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0,weight_nonzero hl ip B m] with j hj hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a₄-a₅*μ p j)*symbol ip B m j = 0 by
      linear_combination he j hj)).resolve_right (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hn)))
  obtain ⟨h₅,h₄⟩ := linear_limit hl h₃
  exact ⟨rfl,rfl,rfl,h₄,h₅⟩

abbrev Five := ℝ × ℝ × ℝ × ℝ × ℝ

def column (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) : Five :=
  (rootSymbol p B j,1,-μ p j,symbol ip B m j,-μ p j * symbol ip B m j)

lemma linear_five (F : Five →ₗ[ℝ] ℝ) (x : Five) :
    F x = F (1,0,0,0,0)*x.1 + F (0,1,0,0,0)*x.2.1 + F (0,0,1,0,0)*x.2.2.1 +
      F (0,0,0,1,0)*x.2.2.2.1 + F (0,0,0,0,1)*x.2.2.2.2 := by
  have he : x = x.1 • ((1,0,0,0,0) : Five) + x.2.1 • ((0,1,0,0,0) : Five) +
      x.2.2.1 • ((0,0,1,0,0) : Five) + x.2.2.2.1 • ((0,0,0,1,0) : Five) +
      x.2.2.2.2 • ((0,0,0,0,1) : Five) := by ext <;> simp
  conv_lhs => rw [he]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

lemma all_columns (W : Sensitivity.Domain ip B m) (hb : 0 < B.b) (hy : dy p.f (state p B) ≠ 0)
    {S : Submodule ℝ Five} (hs : ∀ j > 0, column ip B m j ∈ S) (y : Five) : y ∈ S := by
  by_contra hn
  obtain ⟨F,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have he := independent_rows (a₁:=F (1,0,0,0,0)) (a₂:=F (0,1,0,0,0)) (a₃:=F (0,0,1,0,0))
    (a₄:=F (0,0,0,1,0)) (a₅:=F (0,0,0,0,1)) W hb hy (by
      intro j hj
      have hh : F (column ip B m j) = 0 := hk (hs j hj)
      rw [linear_five] at hh
      dsimp only [column] at hh
      linear_combination hh)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  exact hf (by rw [linear_five]; simp only [h₁,h₂,h₃,h₄,h₅,zero_mul,add_zero])

end FoldExit.Boundary
