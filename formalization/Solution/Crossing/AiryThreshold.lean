module

public import Solution.Crossing.JoinTimes

@[expose] public section

/-! # Uniform smallness choices for the simultaneous comparison -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

variable {c : Control h l H} {d : Factors c C}

lemma eta_square_small (L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), L*η e^2 ≤ δ := by
  have hu : Tendsto (fun e => L*η e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_at_zero.pow 2).const_mul L
  exact (hu.eventually_lt_const hδ).mono fun _ hx => hx.le

lemma small_choices (d : Factors c C) (hk : 0 < K) (hξ : 0 < ξ) :
    ∃ b₀ ∈ Ioc (0:ℝ) 1, b₀ ≤ ξ ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ {σ} (P : Paths h l e σ), σ ≤ b₀*η e^2 → Ready P H ∧ SmallScale d e σ K := by
  have hf := d.positive
  let b₀ := min (min 1 ξ) (1/(d.F^2*K))
  have h₁ : b₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : b₀ ≤ ξ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : d.F^2*K*b₀ ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨b₀,⟨by unfold b₀; positivity,h₁⟩,h₂,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ip.hR_inc_pos,Ioo_mem_nhdsGT H.hE,
    Ioo_mem_nhdsGT (half_pos h.width.pos),eta_square_small (c.width*d.F) one_pos]
    with e hi hv ht hq σ P hs
  have hp := eta_positive P.param.1
  refine ⟨⟨hi.2,hv.2,ht.2.le,?_⟩,hq,?_⟩
  · have ha := hs.trans (mul_le_of_le_one_left (sq_nonneg _) h₁)
    refine (pow_le_pow_left₀ P.pos.le ha 2).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one hp.le (eta_unit P) (by decide : 3 ≤ 2*2)).trans_eq (eta_cube P.param.1)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (mul_pos (sq_pos_of_pos hf) hk).le).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) h₃)

structure Switch (P : Paths h l e σ) (δ K : ℝ) : Prop extends JointStart P δ where
  since : θ/e ≤ joinAt P δ
  past : history P (joinAt P δ) (K*(σ/η e))
  slow : ‖Transport.dv P (joinAt P δ)‖ ≤ K*σ
  mean : |Transport.da P (joinAt P δ)| ≤ K*(σ/η e)

def switchCost (d : Factors c C) (K : ℝ) := c.width*d.F*K

lemma switch_of_compare (d : Factors c C) (q : JointStart P δ) (hs : θ/e ≤ joinAt P δ)
    (hk : 0 < K) (hh : compared d P (joinAt P δ) K) : Switch P δ (switchCost d K) := by
  have ho : 1 ≤ c.width*d.F := one_le_mul_of_one_le_of_one_le c.width_one d.one
  have hp := eta_positive P.param.1
  refine ⟨q,hs,hh.2.2.mono (le_of_eq (by unfold switchCost; ring)),hh.2.1.le.trans ?_,
    hh.1.le.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le ho) P.pos.le
  have hσ := P.pos
  have hf := d.positive
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ d.F*(K*σ)/η e) c.width_one).trans_eq
    (by unfold switchCost; ring)

end FoldExit.Crossing
