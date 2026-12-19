import StableHeat.Counting.Read

/-! Equivalence between the conventional count formulation and the deterministic-test formulation, with the same random measure on exactly the same filtered space. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

variable [IsProbabilityMeasure P]

namespace Rain
variable (R : Rain a P ℱ)

lemma conditional_read (hs : 0 ≤ s) (h : Slab a s t f) (hA : MeasurableSet[ℱ s] A)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω in A, g (raw R.N f ω) ∂P) =
      P.real A * ∫ ω, g (raw Cloud.N f ω) ∂Cloud.base a := by
  have hn := (later_meas s).comp R.measurable
  have he := (indep_law (ℱ s) hn).mp (R.future s hs) A hA
  rw [← Measure.map_map (μ := P) (later_meas s) R.measurable,R.shared_law,shared,
    Measure.map_map (later_meas _) cloud_meas] at he
  have hi := congrArg (fun ν : Measure (Measure Mark) => ∫ μ, g (read f μ) ∂ν) he
  have hm : Measurable (fun μ => g (read f μ)) := hg.comp (mread h.meas)
  simp only [integral_smul_measure,integral_map hn.aemeasurable hm.aestronglyMeasurable,
    integral_map ((later_meas s).comp cloud_meas).aemeasurable hm.aestronglyMeasurable,
    comp_apply,read_later h,smul_eq_mul] at hi
  exact hi

lemma mean (hs : 0 ≤ s) (h : Slab a s t f) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, raw R.N f ω ∂P) = P.real A * ∫ p, f p ∂intensity a :=
  (R.conditional_read hs h hA measurable_id').trans
    (congrArg (P.real A * ·) (Cloud.raw_int _ h.meas h.integrable).2.2)

lemma laplace (hs : 0 ≤ s) (h : Slab a s t f) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, exp (-raw R.N f ω) ∂P) =
      P.real A * exp (∫ p, exp (-f p)-1 ∂intensity a) := by
  have he := Cloud.law_slab h MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
  rw [setIntegral_univ,probReal_univ,one_mul] at he
  exact (R.conditional_read hs h hA (g := fun x => exp (-x)) (by fun_prop)).trans
    (congrArg (P.real A * ·) he)

def toNoise : Noise a P ℱ where
  N := R.N
  usual := R.usual
  complete := R.complete
  support := R.support
  adapted := fun hs ht h => R.adapted_raw hs ht h
  finite := fun _ _ h => R.integrable h
  mean := fun hs _ h _ hA => R.mean hs h hA
  law := fun hs _ h _ hA => R.laplace hs h hA

end Rain

/-- Both conversions leave the random measure unchanged pointwise. -/
def equivalence (a : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ m) :
    Rain a P ℱ ≃ Noise a P ℱ where
  toFun := Rain.toNoise
  invFun := toRain
  left_inv _ := rfl
  right_inv _ := rfl

theorem same_measure (R : Rain a P ℱ) : ((equivalence a P ℱ) R).N = R.N := rfl

theorem same_noise (R : Noise a P ℱ) : ((equivalence a P ℱ).symm R).N = R.N := rfl

end StableHeat.Counting

