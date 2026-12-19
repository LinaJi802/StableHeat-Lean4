import checks.EnergyOnSet

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

lemma ratio_change (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hf : 0 ≤ f z)
    (hw : 0 < t) (r) :
    jumpRatio E f (z,r/(F a z*root a t)) =
      exp (-r*(f z/t)^(1/a)) * (1+lin E f z t*r) := by
  have hp := (spectral.1 a ha).positive z
  have ht : 0 < root a t := rpow_pos_of_pos hw _
  have he : root a (f z/t) = root a (f z)/root a t := div_rpow hf hw.le _
  have he₁ : -(F a z*root a (f z)*(r/(F a z*root a t))) = -r*root a (f z/t) := by
    rw [he]; field_simp
  have he₂ : G E z*root a (f z)*(r/(F a z*root a t))/pair f (G E) = lin E f z t*r := by
    rw [lin,he]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [jumpRatio,hit,hit,he₁,he₂]
  rfl

lemma mark_change (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hf : Slice f) (hg : Slice g) (hw : 0 < f z + g z) :
    let m := f z + g z
    (∫⁻ l, ENNReal.ofReal (square E f g (z,l)) ∂nu a) =
      ENNReal.ofReal (F a z^a*m) * ∫⁻ r, ENNReal.ofReal
        (contrast a (f z/m) (g z/m) 1 (lin E f z m) (lin E g z m) r) ∂nu a := by
  have hp := (spectral.1 a ha).positive z
  have ht : 0 < root a (f z+g z) := rpow_pos_of_pos hw _
  have hm : Measurable (fun l => ENNReal.ofReal (square E f g (z,l))) :=
    ((msquare ha E hf hg).comp ((measurable_const (a := z)).prodMk measurable_id')).ennreal_ofReal
  dsimp only
  rw [Both.substitution (mul_pos hp ht) hm,mul_rpow hp.le ht.le,root_pow (zero_lt_one.trans ha.1) hw.le]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [square,one_wave ha E _ _ (hf.nn _) hw,one_wave ha E _ _ (hg.nn _) hw]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.ratio_change
#print axioms Manuscript.Details.mark_change

