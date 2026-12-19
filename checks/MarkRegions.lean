import checks.IntensityBand
import StableHeat.Approx.Gates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
variable {a : ℝ}

def jumpWindow (n : ℕ) :=
  Icc (-((n:ℝ)+1)) ((n:ℝ)+1) ×ˢ Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)

def markRegion (T : ℝ) (n : ℕ) := Ioc (0:ℝ) T ×ˢ jumpWindow n

lemma jumpWindow_meas (n : ℕ) : MeasurableSet (jumpWindow n) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma jumpWindow_full {x z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, (x,z) ∈ jumpWindow n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop |x|),ht.eventually (eventually_ge_atTop z),
    ht.eventually (eventually_ge_atTop (1/z))] with n hx hv hw
  exact ⟨abs_le.mp hx,(div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    ((div_le_iff₀' hz).mp hw),hv⟩

lemma markRegion_box (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) (n : ℕ) :
    Box a 0 T (markRegion T n) := by
  have hz : 0 < 1/((n:ℝ)+1) := by positivity
  have hs : nu a (Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)) < ∞ :=
    lt_of_le_of_lt (measure_mono fun _ h => (half_lt_self hz).trans_le h.1)
      (tail_mass ha (half_pos hz)).2
  refine ⟨measurableSet_Ioc.prod (jumpWindow_meas n),?_,fun _ hp => hp.1⟩
  rw [intensity,markRegion,jumpWindow,Measure.prod_prod,Measure.prod_prod]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt (Measure.restrict_le_self _)
    measure_Ioc_lt_top) (ENNReal.mul_lt_top measure_Icc_lt_top hs)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.jumpWindow_full
#print axioms StableHeat.Growth.Sampling.Quadratic.markRegion_box

