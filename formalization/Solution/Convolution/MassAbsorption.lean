module

public import Solution.Convolution.WeightedMass

@[expose] public section

/-! # Closing the coupled inequalities before fixing the time window -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Convolution
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}

def coupling (γ L : ℝ) := 2+2/γ*(1+L)

lemma coupling_ge (hγ : 0 < γ) (hl : 0 ≤ L) : 2 ≤ coupling γ L :=
  le_add_of_nonneg_right (by positivity)

lemma mass_rearrange (hγ : 0 < γ) (hl : 0 ≤ L) (ha : a ∈ Icc (0:ℝ) 1)
    {u v f z : ℝ} (hv : 0 ≤ v) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hu : u ≤ 2/γ*(L*v+f) + 2*z) :
    a*u ≤ coupling γ L*(v + (a*f+a*z)) := by
  have ha' := ha.1
  have hK := coupling_ge hγ hl
  have h₁ : 2/γ*L ≤ coupling γ L := by unfold coupling; linarith only [show 0 ≤ 2/γ by positivity]
  have h₂ : 2/γ ≤ coupling γ L := by unfold coupling; linarith only [show 0 ≤ 2/γ*L by positivity]
  have h₃ := (mul_le_of_le_one_right (by positivity : 0 ≤ 2/γ*L) ha.2).trans h₁
  linarith only [mul_le_mul_of_nonneg_left hu ha',mul_le_mul_of_nonneg_right h₃ hv,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha' hf),mul_le_mul_of_nonneg_right hK (mul_nonneg ha' hz)]

lemma close_mass (hθ : θ ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hs : θ*L*(K+1) ≤ 1/2) {u v f g z : ℝ}
    (hv : 0 ≤ v) (hf : 0 ≤ f) (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hu : u ≤ K*(v+f)) (hw : v ≤ θ*(L*(u+v)+g)+z) :
    u+v ≤ (3*K+2)*(f+g+z) := by
  have h₁ : θ*L*K ≤ 1/2 := by linarith only [hs,mul_nonneg hθ.1 hl]
  have h₂ : v ≤ 2*(f+g+z) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hu (mul_nonneg hθ.1 hl),
      mul_le_mul_of_nonneg_right h₁ hf,mul_le_mul_of_nonneg_right hs hv,
      mul_le_mul_of_nonneg_right hθ.2 hg,hf]
  linarith only [hu,h₂,mul_le_mul_of_nonneg_left h₂ hk,mul_nonneg hk hg,mul_nonneg hk hz]

def forcingMass (e T a M : ℝ) (F F₁ G G₁ : ℝ → ℝ) :=
  a*mass e T F + a*(mass e T F₁/M) + mass e T G + mass e T G₁/M

structure Coupled (T e γ L a M : ℝ) (U₁ V₁ F F₁ G G₁ : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  slow : 0 < e
  shift : 0 < γ
  lip : 0 ≤ L
  feedback : a ∈ Icc (0:ℝ) 1
  high : 0 < M
  u : Majorant T U₁
  v : Majorant T V₁
  f : Majorant T F
  f₁ : Majorant T F₁
  g : Majorant T G
  g₁ : Majorant T G₁
  fastEq : ∀ t ∈ Icc 0 T, U₁ t ≤
    kernel γ (fun s => γ/2*U₁ s + L*V₁ s + F s) t + kernel M F₁ t
  slowEq : ∀ t ∈ Icc 0 T, V₁ t ≤
    kernel 0 (fun s => e*(L*(a*U₁ s + V₁ s) + G s)) t + kernel (M*e) (fun s => e*G₁ s) t

theorem coupled_mass (h : Coupled T e γ L a M U₁ V₁ F F₁ G G₁) (hT : e*T ≤ 1)
    (hs : e*T*L*(coupling γ L+1) ≤ 1/2) :
    mass e T (fun s => a*U₁ s+V₁ s) ≤
      (3*coupling γ L+2)*forcingMass e T a M F F₁ G G₁ := by
  have he := h.slow.le
  have ha := h.feedback.1
  have hm := h.high.le
  have hv := mass_nn he h.time h.v
  have hf := mass_nn he h.time h.f
  have hf' := div_nonneg (mass_nn he h.time h.f₁) hm
  have hk : 0 ≤ coupling γ L := (by norm_num : (0:ℝ) ≤ 2).trans (coupling_ge h.shift h.lip)
  have hu := mass_rearrange h.shift h.lip h.feedback hv hf hf'
    (fast_mass h.time he h.shift h.high h.lip h.u h.v h.f h.f₁ h.fastEq)
  have hw := slow_mass h.time h.slow h.high h.lip ha h.u h.v h.g h.g₁ h.slowEq
  rw [mass_add _ h.time (h.u.left ha) h.v,mass_left]
  exact close_mass ⟨mul_nonneg he h.time,hT⟩ h.lip hk hs hv
    (add_nonneg (mul_nonneg ha hf) (mul_nonneg ha hf')) (mass_nn he h.time h.g)
    (div_nonneg (mass_nn he h.time h.g₁) hm) hu hw

end FoldExit.Convolution
