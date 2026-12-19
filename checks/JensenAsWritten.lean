import checks.InverseProfile

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


local notation "Xₛ" => transported r x (scaledX a r f)
local notation "πₛ" => transported r x (scaledPi a D r x f g)
local notation "gₛ" => massRatio a D r x f g
local notation "Fₛ" => infiniteTest a r x
local notation "Iₛ" => Istar a D r (Fₛ) f g
local notation "Jₛ" => J a D r (Fₛ) f g
local notation "Yₛ" => bar a r x f (broad δ)
local notation "Rₛ" => ratio a D r x f g (fun y => broad δ y ^ dual a)
local notation "Mₛ" => (1/a)^a * ∫ v, ENNReal.toReal (Measure.rnDeriv (πₛ) (Xₛ) v) ^ a ∂Xₛ

variable {K : ℝ}
local notation "dₛ" => 8*δ*dual a
local notation "Aₛ" => fun y => spatial a C y ^ (-(dₛ))
local notation "Bₛ" => fun y => broad δ y ^ dual a
local notation "Nₛ" => ratio a D r x f g (Aₛ)
local notation "Pₛ" => ratio a D r x f g (spatial a C)

lemma larger_test (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D)
    (x) (hV : Data V) (hW : Data W) (hle : ∀ y, V y ≤ W y) :
    ratio a D r x f g V ≤ ratio a D r x f g W := by
  have hv := infinite_data ha hr x
  apply div_le_div_of_nonneg_right _ hD.le
  exact integral_mono_ae (weighted_integrable S (prod_data hv (centered_data hV r x)))
    (weighted_integrable S (prod_data hv (centered_data hW r x)))
    ((excess_nn S hv).mono fun _ hh => mul_le_mul_of_nonneg_left (hle _) hh)

lemma Confining.jensen_exact (H : Confining a C K) (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (he : D = spread (Fₛ) f g) (hD : 0 < D) (hd : 0 < δ) :
    (Pₛ)^(-(8*δ/(p a*a))) ≤ Nₛ ∧ Nₛ ≤ Rₛ := by
  obtain ⟨hh,hu⟩ := H.inverse_below ha hd
  have ht := dual_pos ha.1
  have hp := (H.normalized S ha hr he hD).1
  rw [← dual_scale ha.1]
  refine ⟨?_,larger_test S ha hr hD x hh (powered_broad ha.1 hd) hu⟩
  exact weighted_below S (infinite_data ha hr x) he hD (spatial_data ha H.positive.le hr x)
    (centered_data hh r x) (by positivity) (zero_lt_one.trans_le hp) le_rfl
    (fun y => zero_lt_one.trans_le (H.one _)) (fun _ => le_rfl)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.larger_test
#print axioms StableHeat.Growth.Sampling.Confining.jensen_exact

