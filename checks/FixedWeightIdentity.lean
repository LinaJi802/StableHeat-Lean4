import checks.MovingPayment

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma stationary_weighted (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hh : h ∈ Ioo (0:ℝ) 1) (x) (he : 0 ≤ ε) :
    let D₀ := fun z => deriv (fun r => weightedPay q ε T P X Y z r x) h
    let J₀ := fun z => weightedIncome q ε T P a u v z h x
    IntegrableOn D₀ (Ioc s t) ∧ IntegrableOn J₀ (Ioc s t) ∧
    weightedPay q ε T P X Y t h x - weightedPay q ε T P X Y s h x =
      (∫ z in Ioc s t, D₀ z) + ∫ z in Ioc s t, J₀ z := by
  let p := fun z => ratio T (z+h) x
  let F := fun z => pay q ε P X Y z h x
  let g := fun z => deriv (fun r => pay q ε P X Y z r x) h + income q ε P a u v z h x
  have hk := stationary_identity q hx hy ha hs hst hh.1 x he
  have hg : IntegrableOn g (Ioc s t) := hk.1.add hk.2.1
  have hp : AbsolutelyContinuousOnInterval p s t := ratio_ac hs hst ht hh x
  have hu : ∀ r ∈ Icc s t, F r-F s = ∫ z in Ioc s r, g z := by
    intro r hr
    obtain ⟨hi,hj,h₁⟩ := stationary_identity q hx hy ha hs hr.1 hh.1 x he
    exact h₁.trans (integral_add hi hj).symm
  obtain ⟨hi,hb⟩ := weighted_primitive hst hp hg hu
  have hj : IntegrableOn (fun z => weightedIncome q ε T P a u v z h x) (Ioc s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hk.2.1).continuousOn_mul hp.continuousOn)
  have hv : (fun z => deriv p z * F z + p z * g z) =ᵐ[volume.restrict (Ioc s t)] fun z =>
      deriv (fun r => weightedPay q ε T P X Y z r x) h + weightedIncome q ε T P a u v z h x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    dsimp only [p,F,g,weightedIncome]
    rw [moving_product q hx hy ⟨hs.trans hz.1.le,hz.2.trans ht⟩ hh he,mul_add,add_assoc]
  have hd : IntegrableOn (fun z => deriv (fun r => weightedPay q ε T P X Y z r x) h) (Ioc s t) :=
    (hi.sub hj).congr (hv.mono fun _ hl => sub_eq_iff_eq_add.mpr hl)
  exact ⟨hd,hj,hb.trans ((integral_congr_ae hv).trans (integral_add hd hj))⟩

end StableHeat.Physical

#print axioms StableHeat.Physical.stationary_weighted

