import StableHeat.Chain.Center

/-! The reverse dyadic clock. Each suffix is the martingale error accumulated from time zero. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


def epoch (J j : ℕ) := grid j - grid J
lemma epoch_anti (J) : Antitone (epoch J) := fun _ _ hij => sub_le_sub_right (grid_anti hij) _
lemma epoch_nn (hj : j ≤ J) : 0 ≤ epoch J j := sub_nonneg.mpr (grid_anti hj)
lemma epoch_le (J j) : epoch J j ≤ grid j := sub_le_self _ (grid_pos _).le
lemma epoch_mem (hj : j ≤ J) : epoch J j ∈ Icc (0:ℝ) 1 :=
  ⟨epoch_nn hj,(epoch_le _ _).trans (grid_le _)⟩
@[simp] lemma epoch_last (J) : epoch J J = 0 := sub_self _
@[simp] lemma epoch_zero (J) : epoch J 0 = 1-grid J := by rw [epoch,grid_zero]
lemma epoch_step (J j) : epoch J (j+1) + grid (j+1) = epoch J j := by
  rw [epoch,epoch,grid_succ]
  ring

def suffix (P : Measure Ω) (ℱ : Filtration ℝ m) (D₀ : ℝ → Ω → ℝ) (J j : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.Ico j J, (P[D₀ (epoch J k) | ℱ (epoch J (k+1))] ω - D₀ (epoch J k) ω)

lemma suffix_step (P : Measure Ω) (ℱ : Filtration ℝ m) (D₀ : ℝ → Ω → ℝ)
    (hj : j < J) (ω : Ω) :
    suffix P ℱ D₀ J j ω =
      (P[D₀ (epoch J j) | ℱ (epoch J (j+1))] ω - D₀ (epoch J j) ω) +
        suffix P ℱ D₀ J (j+1) ω :=
  Finset.sum_eq_sum_Ico_succ_bot hj _

namespace Watch
variable (W₀ : Watch P ℱ T h δ b D₀)
include W₀

omit [IsProbabilityMeasure P] in
lemma suffix_read (hj : epoch J j ≤ T) :
    Measurable[ℱ (epoch J j)] (suffix P ℱ D₀ J j) := by
  apply Finset.measurable_sum
  intro k hk
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
  have he := epoch_anti J hl
  have hm : Measurable[ℱ (epoch J (k+1))] P[D₀ (epoch J k) | ℱ (epoch J (k+1))] :=
    stronglyMeasurable_condExp.measurable
  exact (hm.mono (ℱ.mono (epoch_anti J (show j ≤ k+1 by omega))) le_rfl).sub
    ((W₀.adapted _ ⟨epoch_nn hr.le,he.trans hj⟩).mono (ℱ.mono he) le_rfl)

lemma correction (hj : j ≤ J) (ht : epoch J j ≤ T) :
    ∀ᵐ ω ∂P, |suffix P ℱ D₀ J j ω - (b-D₀ (epoch J j) ω)| ≤ δ*(epoch J j/h) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    filter_upwards [W₀.start] with ω hw
    simp [suffix,hw]
  | of_succ j hj ih =>
    have he := epoch_anti J (Nat.le_succ j)
    filter_upwards [ih (he.trans ht),W₀.error (epoch_nn hj) he ht] with ω hh hg
    rw [suffix_step _ _ _ hj,abs_le]
    rw [abs_le] at hh hg
    rw [sub_div,Nat.succ_eq_add_one] at hg
    constructor <;> linarith

lemma suffix_bound (hj : j ≤ J) (ht : epoch J j ≤ T) :
    ∀ᵐ ω ∂P, |suffix P ℱ D₀ J j ω| ≤ 2 := by
  have h := W₀.hT
  have hi := (div_le_one W₀.hh).mpr (ht.trans h.2)
  have he := mul_le_of_le_one_right W₀.err.1 hi
  filter_upwards [W₀.bound _ ⟨epoch_nn hj,ht⟩,W₀.correction hj ht] with ω hw hk
  rw [abs_le] at hk ⊢
  constructor <;> linarith [W₀.initial.1,W₀.initial.2,W₀.err.2,hw.1,hw.2]

lemma suffix_lp (hj : j ≤ J) (ht : epoch J j ≤ T) :
    MemLp (suffix P ℱ D₀ J j) 2 P :=
  bounded_lp ((W₀.suffix_read ht).mono (ℱ.le _) le_rfl) (W₀.suffix_bound hj ht)

lemma past_product (hi : i ≤ j) (hj : j ≤ J) (ht : epoch J i ≤ T)
    (hm : Measurable[ℱ (epoch J j)] U) (hp : MemLp U 2 P) :
    (∫ ω, U ω * suffix P ℱ D₀ J i ω ∂P) = ∫ ω, U ω * suffix P ℱ D₀ J j ω ∂P := by
  induction hi using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih =>
    have he := (epoch_anti J (Nat.le_succ i)).trans ht
    have hu := hm.mono (ℱ.mono (epoch_anti J hi)) le_rfl
    have hv := W₀.lp ⟨epoch_nn (hi.le.trans hj),ht⟩
    have hn := W₀.suffix_lp (hi.trans_le hj) he
    simp only [suffix_step P ℱ D₀ (hi.trans_le hj),mul_add]
    rw [integral_add (f := fun ω => U ω * (P[D₀ (epoch J i) | ℱ (epoch J (i+1))] ω -
        D₀ (epoch J i) ω)) (g := fun ω => U ω * suffix P ℱ D₀ J (i+1) ω)
      (hp.integrable_mul ((hv.condExp (by norm_num)).sub hv)) (hp.integrable_mul hn),
      orthogonal hu hp hv,zero_add,ih he]

end Watch
end StableHeat.Growth
