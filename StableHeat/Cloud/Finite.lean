import StableHeat.Poisson.Noise
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Finite Poisson configurations

A configuration is recorded without ordering its points. This construction
does not require the intensity to be nonzero. The underlying measurable
space is the space of finite measures with the evaluation σ-algebra.
-/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
abbrev Bin (E : Type*) [MeasurableSpace E] := FiniteMeasure E

def atom (x : E) : Bin E := ⟨Measure.dirac x,inferInstance⟩
def put (b : Bin E) (x : E) := b+atom x

lemma mput {b : S → Bin E} {x : S → E} (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun s => put (b s) (x s)) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
  change Measurable (fun s => ((b s : Measure E) + Measure.dirac (x s)) A)
  simp only [add_apply]
  exact ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp hb)).add
    ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp hx))

lemma put_swap (b : Bin E) (x y) : put (put b x) y = put (put b y) x := add_right_comm _ _ _

lemma mbin {b : S → Bin E} (hb : Measurable b) {F : S → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun s => ∫⁻ x, F s x ∂(b s : Measure E)) := by
  have ha : Measurable (atom : S → Bin S) := Measurable.subtype_mk Measure.measurable_dirac
  have h := (Measure.measurable_lintegral hm).comp (FiniteMeasure.measurable_fun_prod.comp
    (ha.prodMk hb))
  convert h using 1
  ext s
  symm
  change (∫⁻ p, Function.uncurry F p ∂(Measure.dirac s).prod (b s : Measure E)) = _
  rw [lintegral_prod _ hm.aemeasurable,lintegral_dirac' _ (hm.lintegral_prod_right')]
  rfl

def batch (m : Measure E) : ℕ → Measure (Bin E)
  | 0 => Measure.dirac 0
  | n+1 => (m.prod (batch m n)).map (fun p => put p.2 p.1)

variable (m : Measure E) [IsFiniteMeasure m]
instance batch_finite (n) : IsFiniteMeasure (batch m n) := by
  induction n with
  | zero => rw [batch]; infer_instance
  | succ n ih => rw [batch]; infer_instance

lemma expand (n) {F : Bin E → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ b, F b ∂batch m (n+1)) = ∫⁻ x, ∫⁻ b, F (put b x) ∂batch m n ∂m := by
  rw [batch,lintegral_map h (mput measurable_snd measurable_fst)]
  exact lintegral_prod _ (h.comp (mput measurable_snd measurable_fst)).aemeasurable

lemma batch_mass (n) : batch m n univ = m univ ^ n := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    rw [batch,Measure.map_apply (mput measurable_snd measurable_fst) MeasurableSet.univ,
      preimage_univ,← univ_prod_univ,Measure.prod_prod,ih,pow_succ']

def factor (m : Measure E) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-m.real univ)/(n.factorial:ℝ))
def law (m : Measure E) : Measure (Bin E) := Measure.sum fun n => factor m n • batch m n

lemma factor_succ (m : Measure E) (n : ℕ) :
    factor m (n+1) * (↑(n+1) : ℝ≥0∞) = factor m n := by
  simp only [factor,← ENNReal.ofReal_natCast (n+1),← ENNReal.ofReal_mul (by positivity :
    0 ≤ exp (-m.real univ)/((n+1).factorial:ℝ))]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

instance law_probability : IsProbabilityMeasure (law m) := by
  have h := hasSum_one_poissonMeasure (m univ).toNNReal
  constructor
  rw [law,Measure.sum_apply_of_countable]
  refine Eq.trans ?_ ((ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    h.summable).symm.trans (by rw [h.tsum_eq,ENNReal.ofReal_one]))
  refine tsum_congr fun n => ?_
  simp only [smul_apply,smul_eq_mul,batch_mass,factor]
  rw [show m univ ^ n = ENNReal.ofReal (m.real univ ^ n) by
    rw [ENNReal.ofReal_pow measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)],
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [show ((m univ).toNNReal : ℝ) = (m univ).toReal from rfl, measureReal_def]
  congr 1; ring

end StableHeat.Cloud
