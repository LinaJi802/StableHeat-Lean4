import StableHeat.Climb.Path

/-! A uniform lower bound on the whole, finite dyadic grid. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
universe w₀
variable {Ω : Type w₀} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


variable {β : ℝ}
def controller (b δ C : ℝ) := reserve b δ + 10*(C+2*cushion δ)
def altitude (b d δ c C : ℝ) := exp (min (log c) (log d-4)-2*controller b δ C)

omit m in
lemma prefix_two {ω : Ω} (h : PrefixBound Z J δ C ω) (hc : 0 ≤ C) (hj : j ≤ J) :
    |partialSum Z j ω| ≤ δ*j+C := by
  rcases j.eq_zero_or_pos with e|e
  · subst j; simpa [partialSum]
  simpa [partialSum] using h j hj 0 e

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma climb (G₀ : Strategy.{w₀} a L δ b d) (hp : p a < 10/9)
    (hd : 61*δ ≤ 1) (hβ : 62*δ ≤ (β-p a)*log 2) (hl : 2*L^(a-1) ≤ δ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hx : Pin μ η m₀ ξ) (hi : c*grid J^p a ≤ m₀)
    (hb : ∀ k ≤ J, Mix.ledger a L ξ k η ≤ δ*k+C) :
    Likely Q₀ (3/50) (AtGrid Mₜ J β (altitude b d δ c C)) := by
  let _ := q₀.prob
  have hδ := G₀.hd
  have hw := q₀.random_bound G₀.hb hδ J
  have hg := q₀.budget_charges ⟨hδ,by linarith⟩ G₀.hL hl hx hb
  have hn : ∀ᵐ ω ∂Q₀, ∀ i ≤ J, 0 < Mₜ (epoch J i) ω := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun hii => q₀.pos (epoch_mem hii)
  refine ((hw.and hg).weaken (by norm_num : (1:ℝ)/50+2/50 ≤ 3/50)).lift ?_
  filter_upwards [hn,q₀.on_path G₀ J ξ,Share.ae q₀.cap0] with ω hω hpath h₀ hh
  have hstart : c*grid J^p a ≤ branchMass X Y J ω J := by simpa [branchMass,h₀]
  refine height_bound (u := accrued Q₀ ℱ X Y a L δ ξ b J ω) (C := controller b δ C)
    G₀.small hc hp (one_lt_p H.ha) hd hβ hω hstart ?_ ?_
    (fun i h => (hpath i h).2.1) (fun i h => (hpath i h).2.2)
  · intro i h
    have hu := hh.1.one (reserve_nn b hδ) h
    unfold accrued controller
    linarith only [hu,hh.2 i h]
  · intro i h
    have hu := (abs_le.mp (prefix_two hh.1 (reserve_nn b hδ) h)).1
    have he : 0 ≤ partialSum (charges X Y a L δ ξ J) i ω :=
      Finset.sum_nonneg fun j hj => (hpath j ((Finset.mem_range.mp hj).trans_le h)).1
    unfold accrued controller
    linarith only [hu,he,hC,cushion_nn hδ]

end Share

def GridGain (a β k L C c z : ℝ) : Prop :=
  ∀ {Ω : Type w₀} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
    {J : ℕ} {ξ m₀ : ℝ} {H : Twin N μ η X Y u v}, Share H m₀ → Pin μ η m₀ ξ →
    c*grid J^p a ≤ m₀ → (∀ n ≤ J, Mix.ledger a L ξ n η ≤ k*n+C) →
    Likely (shifted P X Y m₀) (3/50) (AtGrid (capital X Y) J β z)

lemma grid_gain (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hβ : p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0,
      ∃ z > 0, GridGain.{w₀} a β k L C c z := by
  have hm := mul_pos (sub_pos.mpr hβ) (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/61)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < (β-p a)*log 2/62 by positivity))] with k hk hk₁ hk₂
  have hd : 0 < k := hk
  have hh := sub_pos.mpr ha.1
  have he := ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
    (p := a-1) (.inr hh.le)).const_mul 2
  rw [zero_rpow hh.ne',mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds hd)] with L hL hl
  intro C hC c hc
  obtain ⟨b,d,G₀⟩ := strategy.{w₀} ha hp (show 0 < L from hL) hd
  refine ⟨altitude b d k c C,exp_pos _,?_⟩
  intro Ω m P hP ℱ N μ η X Y u v J ξ m₀ H q₀ hx hi hb
  exact q₀.climb G₀ hp (by linarith [show k < 1/61 from hk₁])
    (by linarith [show k < (β-p a)*log 2/62 from hk₂]) (le_of_lt hl) hc hC hx hi hb

end StableHeat.Growth
