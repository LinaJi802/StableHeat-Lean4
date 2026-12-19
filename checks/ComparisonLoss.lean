import checks.SpectralInterface
import StableHeat.Geometric.Rate
import StableHeat.Geometric.Profiles
import StableHeat.Geometric.Variables
import StableHeat.Geometric.Integral
import StableHeat.Geometric.Rectangle

/-! Backward rays, rates and change of variables via the Gaussian energy proof. -/
noncomputable section

namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal
variable {a : ℝ}

variable {S : Type*} [MeasurableSpace S] {φ ψ b c : S → ℝ → ℝ} {z : S → ℝ × ℝ}

lemma mH_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun w => H E (b w) (c w)) := mrate a
  (mconst (spectral_by_energy.1 a ha).smooth.continuous.measurable)
  (mconst (G_cont E).measurable) hb hc

lemma mphysical_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) {h x : S → ℝ}
    (hh : Measurable h) (hx : Measurable x)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (fun w => physical E (h w) (x w) (b w) (c w)) := mrate a
  (mkernel (spectral_by_energy.1 a ha).smooth.continuous.measurable _ hh hx)
  (mkernel (G_cont E).measurable _ hh hx) hb hc

end StableHeat.Geometric

namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE Heat Shooting
variable {a η T : ℝ}

lemma U_trajectory_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) :
    Trajectory (U E) (fun t y => -drift₂ a (V a) (U E) t y) := by
  have hb : Form.Bounded (W a) := by rw [W_eq ha]; exact Form.profile_bounded _ (canonical_even ha)
  have he : Function.Even (W a) := by
    rw [W_eq ha]; exact (canonical a ha).W_even (canonical_even ha)
  have H : Trajectory (U E) (fun r x => -(W a (x/√r)/r * U E r x)) := by
    have hu : U E = fun r x => denom E * r^(-(Lambda a+1/2)) * E.H (x/√r) := by
      funext t y
      rw [U,shape,G_eq]; ring
    rw [hu]
    exact (E.H_stationary hb he).pure _
  apply H.replace
  intro t ht y
  rw [drift₂,linear,V,shape,factor_power ha.1 ht ((spectral_by_energy.1 a ha).positive _).le,W]
  ring

lemma inputs_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (he : 0 < η) (x) :
    Inputs a (offset η x (V a)) (offset η x (U E)) := by
  have hf := (spectral_by_energy.1 a ha).positive
  have hp t := add_pos_of_nonneg_of_pos (le_max_right t 0) he
  have hn t y : 0 ≤ offset η x (V a) t y :=
    mul_nonneg (rpow_nonneg (hp _).le _) (hf _).le
  have hm t y : 0 ≤ offset η x (U E) t y :=
    mul_nonneg (rpow_nonneg (hp _).le _) (G_pos E _).le
  have h₁ : Field (offset η x (V a)) := by
    refine field_shape (zero_le_one.trans (one_lt_p ha).le) he x
      (spectral_by_energy.1 a ha).smooth.continuous (hf 0).le (fun y => ?_)
    rw [abs_of_pos (hf y),F_eq ha]
    exact (canonical a ha).le_center (canonical_even ha) _
  obtain ⟨C,hC,hc⟩ := G_bound E
  have h₂ : Field (offset η x (U E)) := field_shape (time_pos ha).le he x (G_cont E) hC.le hc
  exact ⟨⟨h₁,h₁.power (zero_le_one.trans ha.1.le) hn,hn,equation (V_trajectory ha) he _⟩,
    ⟨h₂,field_linear ha.1 h₁ hn h₂,hm,equation (U_trajectory_direct ha E) he _⟩⟩

end StableHeat.Geometric

namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal
variable {a h : ℝ} {b c : ℝ → ℝ}

lemma change_variables_direct (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (E : Ground a)
    (hb : Measurable b) (hc : Measurable c) (hb' : ∀ y, 0 ≤ b y) (hc' : ∀ y, 0 ≤ c y) (x : ℝ) :
    physical E h x b c = ENNReal.ofReal h⁻¹ * (ENNReal.ofReal (h^(-ρ a (Lambda a))) *
      H E (rescale a h x b) (rescale a h x c)) := by
  have hm : Measurable (fun z => ENNReal.ofReal (2*toll a
      (kernel (p a) h x (F a)) (kernel (Lambda a+1/2) h x (G E)) b c z)) :=
    (measurable_const.mul (mtoll a
      (mkernel (spectral_by_energy.1 a ha).smooth.continuous.measurable _ measurable_const measurable_const)
      (mkernel (G_cont E).measurable _ measurable_const measurable_const)
      (mconst hb) (mconst hc) measurable_id')).ennreal_ofReal
  rw [physical,H,rate,change_mark ha.1 hh x hm,rate]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [toll_scale ha hh E hb' hc',mul_left_comm,ENNReal.ofReal_mul (rpow_nonneg hh.le _)]

end StableHeat.Geometric

namespace StableHeat
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

namespace SPDE
end SPDE

namespace Geometric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a τ T : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State}

lemma mintegrand_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (Function.uncurry (integrand E u v)) :=
  mH_direct ha E (mprofile a hu measurable_fst measurable_snd)
    (mprofile a hv measurable_fst measurable_snd)

lemma mI_direct (θ : Measure ℝ) [IsFiniteMeasure θ] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ T) (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (I θ P τ T E u v) :=
  ((measurable_id'.pow_const (-ρ a (Lambda a))).ennreal_ofReal).mul
    ((mintegrand_direct ha E hu hv).lintegral_prod_right (ν := zone θ P τ T))

lemma I_eq_direct (θ : Measure ℝ) [IsFiniteMeasure θ] (τ T)
    (hx : Solution N μ X u) (hy : Solution N μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Ground a) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal h⁻¹ * I θ P τ T E u v h =
      ∫⁻ x, ∫⁻ s in Ioc τ T, average P E u v x s h ∂volume ∂θ := by
  have hm : Measurable (integrand E u v h) := by
    have ht : Measurable (fun _ : Site Ω => h) := measurable_const
    exact mH_direct ha E (mprofile a hx.predictable ht measurable_id')
      (mprofile a hy.predictable ht measurable_id')
  rw [I,zone,lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hk : Measurable (fun z => integrand E u v h (x,z)) := hm.comp (show Measurable (fun z : ℝ × Ω => (x,z)) by fun_prop)
  rw [lintegral_prod _ hk.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => (change_variables_direct ha hh E (hx.predictable.space s ω)
    (hy.predictable.space s ω) (hx.nonneg s ω) (hy.nonneg s ω) x).symm

end Geometric
end StableHeat

namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a τ T : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State}
  {S : Type*} [MeasurableSpace S] {s h x : S → ℝ} {o : S → Ω}

lemma maverage_direct (P : Measure Ω) [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Ground a) (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (hx : Measurable x) (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun w => average P E u v (x w) (s w) (h w)) :=
  (mphysical_direct ha E (hh.comp measurable_fst) (hx.comp measurable_fst)
    (mdensity hu (hs.comp measurable_fst) measurable_snd)
    (mdensity hv (hs.comp measurable_fst) measurable_snd)).lintegral_prod_right'

end StableHeat.Geometric

#print axioms StableHeat.Geometric.mH_direct
#print axioms StableHeat.Geometric.mphysical_direct
#print axioms StableHeat.Geometric.U_trajectory_direct
#print axioms StableHeat.Geometric.inputs_direct
#print axioms StableHeat.Geometric.change_variables_direct
#print axioms StableHeat.Geometric.mintegrand_direct
#print axioms StableHeat.Geometric.mI_direct
#print axioms StableHeat.Geometric.I_eq_direct
#print axioms StableHeat.Geometric.maverage_direct

