import checks.RatioAtScale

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

lemma broad_mass_pos (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (Fₛ) f g) (hD : 0 < D) (hd : 0 < δ) :
    0 < Yₛ := by
  have hd' := zoom_data (broad_data hd) hr a x
  have hn : ∀ᵐ y, 0 ≤ f y * zoom a r x (broad δ) y :=
    Eventually.of_forall fun y => mul_nonneg (S.high.nn y) (hd'.nn y)
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (S.high.integral hd'.toBB)).mp
    (le_antisymm h (integral_nonneg_of_ae hn))
  obtain ⟨_,hs⟩ := excess_int S (infinite_data ha hr x)
  have hh : excess (Fₛ) f g =ᵐ[volume] 0 := by
    filter_upwards [hz,S.order] with y hy ho
    have hp : 0 < zoom a r x (broad δ) y := mul_pos (rpow_pos_of_pos hr _) (exp_pos _)
    have hf : f y = 0 := (mul_eq_zero.mp hy).resolve_right hp.ne'
    have hg : g y = 0 := (ho.trans_eq hf).antisymm (S.low.nn y)
    simp only [excess,hf,hg,sub_self,zero_mul,Pi.zero_apply]
  apply hD.ne'
  rw [he,← hs,integral_congr_ae hh]
  simp only [Pi.zero_apply,integral_zero]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.broad_mass_pos

