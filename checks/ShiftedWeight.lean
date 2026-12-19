import checks.HeatIdentityStatement
import checks.JumpAverages

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

def extendX {Ω : Type*} (X : Path Ω) : SPDE.Path Ω := fun t => X t.toNNReal

lemma timeWeight_eq (T r : ℝ) : timeWeight T r = Physical.omega T r :=
  congrFun (Statement.diffuse_eq SPDE.ψ_meas) (T+1-r)

lemma weighted_integral (T r) (f : ℝ → ℝ) :
    (∫ x, timeWeight T r x * f x) =
    (∫ x, Physical.ratio T r x * f x ∂SPDE.spatialWeight) := by
  rw [timeWeight_eq,SPDE.spatialWeight,integral_withDensity_eq_integral_toReal_smul
    SPDE.ψ_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (SPDE.ψ_pos x).le,Physical.ratio]
  rw [← mul_assoc,mul_div_cancel₀ _ (SPDE.ψ_pos x).ne']

omit [IsProbabilityMeasure P] in
lemma zeroScore_eq (P : Measure Ω) (T s) (u₀ v₀ : Density Ω) :
    zeroScore P T q.δ q.L u₀ v₀ s =
      Physical.score₀ q T P (extendD u₀) (extendD v₀) s := by
  unfold zeroScore
  simp_rw [weighted_integral]
  rfl

omit m in
lemma smooth_eq (X : Path Ω) (s h x : ℝ) (w : Ω) :
    smooth X s h x w = Bands.heat (extendX X) s h x w :=
  congrFun (Statement.average_eq s h x (X := X)) w

lemma score_eq (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hh : 0 < h)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀)
    (hy : Solution a P 𝓕 N μ Y v₀) (T) :
    score P T q.δ q.L X Y s h = Physical.score q T P (extendX X) (extendX Y) s h := by
  apply Eq.trans _ (Physical.score_eq q T ((dynamics_iff hn ha).mp hx)
    ((dynamics_iff hn ha).mp hy) hs hh).2.symm
  unfold score
  simp_rw [weighted_integral,smooth_eq]
  rfl

lemma deficit_eq (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀)
    (hy : Solution a P 𝓕 N μ Y v₀) (T) :
    deficit P τ T q.δ q.L X Y u₀ v₀ h =
      Physical.deficit q τ T P (extendX X) (extendX Y) (extendD u₀) (extendD v₀) h := by
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro s hs
  exact congrArg₂ (· - ·) (zeroScore_eq q P T s u₀ v₀)
    (score_eq q ha (hτ.trans hs.1.le) hh hn hx hy T)

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.timeWeight_eq
#print axioms Manuscript.Remainders.weighted_integral
#print axioms Manuscript.Remainders.score_eq
#print axioms Manuscript.Remainders.deficit_eq

