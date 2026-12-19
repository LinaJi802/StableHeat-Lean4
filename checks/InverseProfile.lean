import checks.TransportTests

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

lemma dual_scale (ha : 1 < a) (δ) : 8*δ*dual a = 8*δ/(p a*a) := by
  have hp := zero_lt_one.trans ha
  have hh := sub_pos.mpr ha
  rw [dual,p]
  field_simp

lemma powered_broad (ha : 1 < a) (hd : 0 < δ) : Data (Bₛ) := by
  have he : (Bₛ) = broad (δ*dual a) := by
    funext y
    rw [broad,broad,← exp_mul]
    ring_nf
  rw [he]
  exact broad_data (mul_pos hd (dual_pos ha))

lemma spatial_borel (ha : a ∈ Ioo (1:ℝ) 2) (C) : Measurable (spatial a C) :=
  (measurable_const.mul bell_data.meas).div (spectral.1 a ha).smooth.continuous.measurable

lemma Confining.inverse_below (H : Confining a C K) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) :
    Data (Aₛ) ∧ ∀ y, (Aₛ) y ≤ (Bₛ) y := by
  have hp := dual_pos ha.1
  have hn := neg_nonpos.mpr (by positivity : 0 ≤ 8*δ*dual a)
  have hm : ∀ y, 0 ≤ (Aₛ) y := fun y => rpow_nonneg (zero_le_one.trans (H.one y)) _
  refine ⟨⟨BB.of_nonneg ((spatial_borel ha C).pow_const _) hm
    (fun y => rpow_le_one_of_one_le_of_nonpos (H.one y) hn),hm⟩,?_⟩
  intro y
  refine (rpow_le_rpow_of_nonpos (exp_pos _) (H.lower y) hn).trans_eq ?_
  dsimp only
  rw [broad,← exp_mul,← exp_mul]
  ring_nf

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.dual_scale
#print axioms StableHeat.Growth.Sampling.powered_broad
#print axioms StableHeat.Growth.Sampling.spatial_borel
#print axioms StableHeat.Growth.Sampling.Confining.inverse_below

