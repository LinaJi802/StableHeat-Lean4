import StableHeat.Climb.Numbers

/-! Converting the two bounded observations into a one-step logarithmic estimate. -/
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


def branchMass (X Y : Path Ω) (J : ℕ) (ω : Ω) (i : ℕ) := capital X Y (epoch J i) ω
def accrued (P : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (a L δ ξ b : ℝ)
    (J : ℕ) (ω : Ω) (i : ℕ) := partialSum (surprises P ℱ X Y b J) i ω +
      10*partialSum (charges X Y a L δ ξ J) i ω

def ValidStep (a d : ℝ) (v w : ℕ → ℝ) (i : ℕ) :=
  -1 ≤ log (v i/v (i+1))+(w (i+1)-w i) ∧
  (v (i+1) ≤ d*grid (i+1)^p a → 4 ≤ log (v i/v (i+1))+(w (i+1)-w i))

lemma step_arithmetic (hx : x ≤ 1) (hy : y ≤ 1) (hv : -1 ≤ v) (hw : capped b s t ≤ log (t/s))
    (he : s ≤ d → 1/2 ≤ x → 1/2 ≤ y → 4 ≤ v)
    (hk : k = v - capped b s t + 10*((1-x)+(1-y))) :
    -1 ≤ log (t/s)+k ∧ (s ≤ d → 4 ≤ log (t/s)+k) := by
  constructor
  · linarith
  · intro hs
    rcases le_total (1/2) x with h|h
    · rcases le_total (1/2) y with e|e
      · linarith [he hs h e]
      linarith
    linarith

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma toll_nn (G₀ : Strategy.{w₀} a L δ b d) (hs : S ∈ Icc (0:ℝ) 1) (hh : 0 < h) (ξ) :
    ∀ᵐ ω ∂Q₀, bg Y a L S h ξ ω ≤ 1 ∧ geo X Y δ S h ξ ω ≤ 1 := by
  filter_upwards [Share.ae H.order,q₀.pos hs] with ω hw hn
  refine ⟨(obs_mem _ (screenTest_data a G₀.hL hh ξ)).2,(div_le_iff₀ hn).mpr ?_⟩
  exact diff_bound (hw S hs) (broad_data G₀.hd h ξ).toBB (window_le (half_pos G₀.hd).le h ξ)

lemma on_path (G₀ : Strategy.{w₀} a L δ b d) (J) (ξ) :
    ∀ᵐ ω ∂Q₀, ∀ i < J, 0 ≤ charges X Y a L δ ξ J i ω ∧
      ValidStep a d (branchMass X Y J ω) (accrued Q₀ ℱ X Y a L δ ξ b J ω) i := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
  have hs := epoch_nn hi
  have ht := (epoch_mem hi.le).2
  have hst := epoch_anti J (Nat.le_succ i)
  have hh := grid_pos (i+1)
  have he := q₀.mean_rise G₀ hs hh ((epoch_step J i).trans_le ht) ξ
  rw [epoch_step] at he
  filter_upwards [q₀.toll_nn G₀ (epoch_mem hi) hh ξ,he,
    q₀.mean_floor hs hst ht G₀.hb.le] with ω hn hω hk
  refine ⟨add_nonneg (sub_nonneg.mpr hn.1) (sub_nonneg.mpr hn.2),?_⟩
  exact step_arithmetic hn.1 hn.2 hk (min_le_right b _) hω (by
    simp only [accrued,partialSum,Finset.sum_range_succ,surprises,gainStep,charges,toll,branchMass,Nat.succ_eq_add_one]
    ring)

end Share
end StableHeat.Growth
