import StableHeat.Steps.Band

/-! The prefix bound for the orthogonal logarithmic increments. -/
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


lemma residual_sq (ℱ : Filtration ℝ m) (s : ℝ) (hu : MemLp U 2 P) :
    (∫ ω, (P[U | ℱ s] ω - U ω)^2 ∂P) ≤ ∫ ω, U ω^2 ∂P := by
  have hp : MemLp P[U | ℱ s] 2 P := hu.condExp (by norm_num)
  have hv := hp.sub hu
  have hh := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hi := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hk : Integrable (fun ω => P[U | ℱ s] ω*(P[U | ℱ s] ω - U ω)) P := hp.integrable_mul hv
  have he := orthogonal (ℱ := ℱ) (s := s) stronglyMeasurable_condExp.measurable hp hu
  refine le_trans (b := ∫ ω, U ω^2 + 2*(P[U | ℱ s] ω*(P[U | ℱ s] ω - U ω)) ∂P) ?_ ?_
  · refine integral_mono hh (hi.add (hk.const_mul _)) ?_
    intro ω
    change (P[U | ℱ s] ω-U ω)^2 ≤ U ω^2+2*(P[U | ℱ s] ω*(P[U | ℱ s] ω-U ω))
    linarith only [sq_nonneg (P[U | ℱ s] ω)]
  rw [integral_add hi (hk.const_mul _),integral_const_mul,he,mul_zero,add_zero]

def surprises (P : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (b : ℝ) (J i : ℕ) (ω : Ω) :=
  stepMean P ℱ X Y b (epoch J (i+1)) (epoch J i) ω - gainStep X Y b (epoch J (i+1)) (epoch J i) ω

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
local notation "Δ" => surprises Q₀ ℱ X Y
include q₀

lemma surprise_lp (hi : i < J) (hb : 0 < b) :
    MemLp (Δ b J i) 2 Q₀ := by
  have hu := (q₀.step_moment (epoch_nn hi) (epoch_anti J (Nat.le_succ i))
    (epoch_mem hi.le).2 hb.le).1
  exact (hu.condExp (by norm_num)).sub hu

omit q₀ [IsProbabilityMeasure P] in
lemma surprise_read (H : Twin N μ η X Y u u') (hi : i < J) (b m₀ : ℝ) :
    Measurable[ℱ (epoch J i)] (surprises (shifted P X Y m₀) ℱ X Y b J i) := by
  have hst := epoch_anti J (Nat.le_succ i)
  exact (stronglyMeasurable_condExp.measurable.mono (ℱ.mono hst) le_rfl).sub
    (H.gain_read (epoch_nn hi) hst b)

lemma fluctuations (hb : 0 < b) (J) : Fluct Q₀ (Δ b J) J (b^2+4) decayStep := by
  let _ := q₀.prob
  refine ⟨fun _ hi => q₀.surprise_lp hi hb,by positivity,decay_mem,?_⟩
  intro i j hij hj
  have hi := hij.trans_lt hj
  have hu := q₀.step_moment (epoch_nn hi) (epoch_anti J (Nat.le_succ i))
    (epoch_mem hi.le).2 hb.le
  rcases hij.eq_or_lt with e|e
  · subst j
    simp only [tsub_self,pow_zero,mul_one,← sq]
    exact (residual_sq ℱ _ hu.1).trans hu.2
  have hm := (surprise_read H hj b m₀).mono (ℱ.mono (epoch_anti J e)) le_rfl
  exact (orthogonal hm (q₀.surprise_lp hj hb) hu.1).trans_le
    (mul_nonneg (by positivity) (pow_nonneg decay_mem.1.le _))

end Share

def reserve (b δ : ℝ) := prefixAllowance (scatter (b^2+4) decayStep) δ (1/50)
lemma reserve_nn (b : ℝ) (hd : 0 < δ) : 0 ≤ reserve b δ := prefix_nn _ hd (by norm_num)

lemma Share.random_bound (q₀ : Share H m₀) (hb : 0 < b) (hd : 0 < δ) (J) :
    Likely (shifted P X Y m₀) (1/50)
      (PrefixBound (surprises (shifted P X Y m₀) ℱ X Y b J) J δ (reserve b δ)) := by
  let _ := q₀.prob
  exact (q₀.fluctuations hb J).likely
    (fun _ hi => (surprise_read H hi b m₀).mono (ℱ.le _) le_rfl) hd (by norm_num)

end StableHeat.Growth
