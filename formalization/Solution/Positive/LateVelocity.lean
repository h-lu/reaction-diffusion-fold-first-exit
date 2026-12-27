module

public import Solution.Positive.EarlierTransfer

@[expose] public section

/-! # Left velocities and strict positivity of the exit speed -/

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

def lapOf (p : Model) (u : X) := bundle (fun j => -μ p j * u j)

lemma lap_value (h : lap p u v) : lapOf p u = v := by
  have hh : (fun j => -μ p j * u j) = (v : ℕ → ℝ) := funext fun j => (h j).symm
  unfold lapOf
  rw [hh]
  ext j
  exact bundle_apply_of_mem v.property j

def velocity (p : Model) (ε : ℝ) (x : Input) : Input :=
  (lapOf p x.1 + F p 0 ε x.1 x.2, ε • (lapOf p x.2 + G p 0 ε x.1 x.2))

lemma Live.motion (H : Live J ε A) (hx : x ∈ ball p B)
    (ht : t ∈ Icc (θ/ε) (m.run 0 ε x).t) :
    let r := m.run 0 ε x
    HasDerivWithinAt (state r) (velocity p ε (state r t)) (Iic t) t ∧
      lap p (r.u t) (lapOf p (r.u t)) ∧ lap p (r.v t) (lapOf p (r.v t)) := by
  have he := H.param.1
  have h₀ := (div_pos h.time.1 he).trans_le ht.1
  have h₂ := (le_div_iff₀ he).mpr (by linarith only [H.short] : 2*ε ≤ θ)
  obtain ⟨q⟩ := Transport.entry_motion (h.H.entry 0 x hx _ H.param) J.op H.op
    ⟨h₀,ht.2⟩ (h₂.trans ht.1) h.time.1 ((div_le_iff₀' he).mp ht.1) le_rfl
  simp only [velocity,lap_value q.lapU,lap_value q.lapV,sub_add_cancel]
  exact ⟨q.fast.prodMk q.slow,q.lapU,q.lapV⟩

lemma section_speed (h : separates B.ρ r₁) (ht : 0 < r₁.t) (hh : avg (r₁.u r₁.t) = B.ρ)
    (hd : HasDerivWithinAt (state r₁) x (Iic r₁.t) r₁.t) : rise B.ρ ≤ avg x.1 := by
  have h₁ : HasDerivWithinAt (fun s => avg (r₁.u s)) (avg x.1) (Iic r₁.t) r₁.t :=
    (avgCLM.comp (ContinuousLinearMap.fst ℝ X X)).hasFDerivAt.comp_hasDerivWithinAt _ hd
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp h₁
  rw [Iic_sdiff_right] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT ht,Ioo_mem_nhdsLT (sub_lt_self r₁.t one_pos)] with s hs hs'
  have hb := h s ⟨hs.1.le,hs.2.le⟩
  rw [min_eq_right (by linarith only [hs'.1] : r₁.t-s ≤ 1)] at hb
  rw [slope_def_field,hh,le_div_iff_of_neg (sub_neg.mpr hs.2)]
  linarith only [hb]

lemma Live.cross (P : Live J a A) (hx : x ∈ ball p B) :
    let r := m.run 0 a x
    0 < avg (velocity p a (state r r.t)).1 :=
  (rise_pos h.H.hρ).trans_le (section_speed (P.separation hx) (P.pos hx) (P.hits hx)
    (P.motion hx (right_mem_Icc.mpr (later J P.param hx).le)).1)

end FoldExit.Positive
