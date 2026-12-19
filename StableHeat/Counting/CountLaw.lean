import StableHeat.Counting.Process
import Mathlib.MeasureTheory.Function.Floor

/-! For the canonical configuration, a finite region has Poisson counts even after restriction to an event untouched by insertions in that region. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud
variable {E : Type*} [MeasurableSpace E] {ξ : Measure E} [SigmaFinite ξ]
  {G : Set E} {H : Set (Config E)}

lemma coefficient (hG : MeasurableSet G) (hf : ξ G < ∞)
    (hH : MeasurableSet H) (hi : Fixed ξ G H) (k : ℕ) :
    coeff ξ G (H.indicator 1) k =
      prob ξ H * poissonMeasure (ξ G).toNNReal {k} := by
  let c := ξ.real G
  have hc : 0 ≤ c := measureReal_nonneg
  have he : ENNReal.ofReal c = ξ G := ENNReal.ofReal_toReal hf.ne
  have hm : Measurable (H.indicator (1 : Config E → ℝ≥0∞)) :=
    measurable_const.indicator hH
  have hh : ∀ᵐ ω ∂prob ξ, ∀ x ∈ G, H.indicator (1 : Config E → ℝ≥0∞) (add ξ ω x) =
      1 * H.indicator 1 ω := by
    filter_upwards [hi] with ω hw x hx
    by_cases h : ω ∈ H
    · rw [indicator_of_mem ((hw x hx).mpr h),indicator_of_mem h,one_mul]; rfl
    rw [indicator_of_notMem (mt (hw x hx).mp h),indicator_of_notMem h,mul_zero]
  simp only [poissonMeasure_singleton,ENNReal.coe_toNNReal_eq_toReal]
  change _ = prob ξ H * ENNReal.ofReal (exp (-c) * c^k / k.factorial)
  induction k with
  | zero =>
    have hx := generate ξ hG hf hm (measurable_const (a := (1:ℝ≥0∞))) hc
      (by rw [setLIntegral_one,he]) hh
    rw [lintegral_indicator_one hH] at hx
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    rw [hx,mul_right_comm,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,
      exp_zero,ENNReal.ofReal_one,one_mul]
  | succ k ih =>
    apply (ENNReal.mul_right_inj (by positivity : (↑(k+1):ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)).mp
    rw [recur ξ hG hm (measurable_const (a := (1:ℝ≥0∞))) hh,setLIntegral_one,ih,← he,
      mul_left_comm,mul_left_comm (↑(k+1):ℝ≥0∞),← ENNReal.ofReal_mul hc,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp

lemma count_map (hG : MeasurableSet G) (hf : ξ G < ∞) (hH : MeasurableSet H)
    (hi : Fixed ξ G H) :
    ((prob ξ).restrict H).map (fun ω => N ω G) = prob ξ H • poisson (ξ G) := by
  let K := fun ω : Config E => ⌊(N ω G).toReal⌋₊
  have hm : Measurable K := (mN_eval hG).ennreal_toReal.nat_floor
  have he : ∀ᵐ ω ∂(prob ξ).restrict H, (K ω : ℝ≥0∞) = N ω G := by
    filter_upwards [ae_restrict_of_ae (integer_count ξ hG hf)] with ω hw
    obtain ⟨k,hk⟩ := hw
    rw [show K ω = k by rw [show K ω = ⌊(N ω G).toReal⌋₊ from rfl,hk,
      ENNReal.toReal_natCast,Nat.floor_natCast],hk]
  have hk : ((prob ξ).restrict H).map K =
      prob ξ H • poissonMeasure (ξ G).toNNReal := by
    refine Measure.ext_of_singleton fun k => ?_
    rw [Measure.map_apply hm (measurableSet_singleton _),smul_apply,smul_eq_mul,
      ← coefficient hG hf hH hi]
    have eq : K ⁻¹' {k} =ᵐ[(prob ξ).restrict H] {ω | N ω G = k} := by
      filter_upwards [he] with ω hw
      simp [← hw]
    have hd : MeasurableSet {ω | N ω G = k} := (mN_eval hG) (measurableSet_singleton _)
    rw [measure_congr eq,Measure.restrict_apply hd,coeff,term,indicator_indicator,
      lintegral_indicator_one (hd.inter hH)]
  rw [← Measure.map_congr he]
  change ((prob ξ).restrict H).map ((Nat.cast : ℕ → ℝ≥0∞) ∘ K) = _
  rw [← Measure.map_map (g := (Nat.cast : ℕ → ℝ≥0∞)) Measurable.of_discrete hm,
    hk,Measure.map_smul,poisson]
  exact Measurable.of_discrete.aemeasurable

lemma marginal (hG : MeasurableSet G) (hf : ξ G < ∞) :
    (prob ξ).map (fun ω => N ω G) = poisson (ξ G) := by
  simpa using count_map hG hf MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)

end StableHeat.Counting

