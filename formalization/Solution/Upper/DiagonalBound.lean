module

public import Solution.Upper.IsolateThird

@[expose] public section

/-! # Quantitative extraction of the third term from rapidly decreasing errors -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.AiryAsymp
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

def powerData (p : Model) (B : Box) (m : Family) (A₀ : Airy) (f : ℕ → Input → Exit)
    (E' : ℝ) :=
  ∀ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B,
    leading (terms p n B m A₀ f x) (terms p 0 B m A₀ f x) ≤ C * q p n ^ (-c) ∧
    ∀ e ∈ Ioo 0 E', size (actual n m e x - actual 0 m e x) ≤
      C * (q p n ^ (-c) + e / q p n ^ (p.h+1))

lemma powerData.at_scale (hw : powerData p B m A₀ f E') :
    ∃ K > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B,
      let s := 1/q p n^(p.h+1)
      leading (terms p n B m A₀ f x) (terms p 0 B m A₀ f x) ≤ K*s^17 ∧
      ∀ e ∈ Ioo 0 E', size (actual n m e x - actual 0 m e x) ≤ K*(s^17 + e*s) := by
  obtain ⟨K,hK,hb⟩ := hw (((p.h+1)*17:ℕ):ℝ) (by positivity)
  refine ⟨K,hK,?_⟩
  intro n hn x hx s
  have hi : q p n ^ (-(((p.h+1)*17:ℕ):ℝ)) = s^17 := by
    rw [Real.rpow_neg (q_pos p n).le,Real.rpow_natCast,pow_mul,← inv_pow]
    simp [s]
  obtain ⟨ho,he⟩ := hb n hn x hx
  rw [hi] at ho he
  exact ⟨ho,fun e ht => (he e ht).trans_eq (by unfold s; ring)⟩

theorem powerData.third (hw : powerData p B m A₀ f E') (he' : 0 < E')
    (ht : expansion p B m A₀ f E') :
    ∃ M > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B, size (f n x-f 0 x) ≤ M/q p n^(p.h+1) := by
  obtain ⟨K,hK,hb⟩ := hw.at_scale
  obtain ⟨C,hC,hc⟩ := Estimate.expansion_bound ht
  let A := min (E'/2) 1
  have ha : 0 < A := lt_min (half_pos he') one_pos
  refine ⟨2*K/A+K+2*C,by positivity,?_⟩
  intro n hn x hx
  let s := 1/q p n^(p.h+1)
  have hs : 0 < s := one_div_pos.mpr (pow_pos (q_pos _ _) _)
  have hs' : s ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (q_ge_one p n)) |>.trans_eq (one_div_one)
  let e := A*s^16
  have he : 0 < e := mul_pos ha (pow_pos hs _)
  have he₁ : e ≤ A := mul_le_of_le_one_right ha.le (pow_le_one₀ hs.le hs')
  have he₂ : e ∈ Ioo 0 E' := ⟨he,he₁.trans_lt ((min_le_left _ _).trans_lt (half_lt_self he'))⟩
  have h₁ := isolate_third ⟨he,he₁.trans (min_le_right _ _)⟩
    ((hc n x hx).2 e he₂) ((hc 0 x hx).2 e he₂)
  obtain ⟨h₂,h₃⟩ := hb n hn x hx
  have h₄ := weight_power hs ⟨ha,show A ≤ 1 from min_le_right _ _⟩ (show e = A*s^16 from rfl)
  have h₅ := h₁.trans (add_le_add (add_le_add (h₃ e he₂) h₂)
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*C)))
  apply le_of_mul_le_mul_left _ he
  rw [div_eq_mul_one_div]
  change _ ≤ e*((2*K/A+K+2*C)*s)
  exact h₅.trans_eq (by change K*(s^17+e*s)+K*s^17+2*C*(e*s) = _; unfold e; field_simp; ring)

end FoldExit.Upper
