import checks.IntegratedWindow

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}
variable (I : Window h l)

theorem local_envelope (M : Model a) (R) :
    ∃ C > 0, ∀ {ε h l : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h →
      Local a R 1 h f → Local a R 1 l g → ∀ r > 0,
      maxDeviation a ε (fun y => f y+g y) (log r)/r ≤ C*middleDensity a ε h l r := by
  obtain ⟨D,hD,hd⟩ := deficit M.ha
  let C := max (max D (M.lateC R)) a
  have h₁ : D ≤ C := (le_max_left ..).trans (le_max_left ..)
  have h₂ : M.lateC R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have h₃ : a ≤ C := le_max_right ..
  refine ⟨C,hD.trans_le h₁,?_⟩
  intro ε h l f g he hh J K r hr
  have hp := J.hh
  have hq := K.hh
  rw [middleDensity,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [mul_add,mul_add]
  refine ciSup_le fun z => ?_
  exact (Gap.model_deviation_bound M he hh J K hr z (hd _ he _ hr)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))
        (mul_le_mul_of_nonneg_right h₃ (by positivity)))

theorem local_integral (M : Model a) (R) :
    ∃ C > 0, ∀ {ε h l s t : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h →
      Local a R 1 h f → Local a R 1 l g → 0 < s → s ≤ t →
      totalDeviation a ε (fun y => f y+g y) s t ≤ C*(∫ r in s..t, middleDensity a ε h l r) := by
  obtain ⟨C,hC,hc⟩ := local_envelope M R
  refine ⟨C,hC,?_⟩
  intro ε h l s t f g he hh J K hs ht
  have h := continuous_deviation_norm M he (J.hg.add K.hg) (J.decays.add K.decays)
  rw [deviation_change_of_time hs ht,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht ?_ ((middle_integrable M.ha ε _ _ hs ht).const_mul _)
    (fun r hr => hc he hh J K r (hs.trans_le hr.1))
  apply ContinuousOn.intervalIntegrable_of_Icc ht
  intro r hr
  have hp := (hs.trans_le hr.1).ne'
  exact ((h.continuousAt.comp (continuousAt_log hp)).div (continuousAt_id' r) hp).continuousWithinAt

end StableHeat.Mix

#print axioms StableHeat.Mix.local_envelope
#print axioms StableHeat.Mix.local_integral

