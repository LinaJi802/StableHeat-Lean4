import StableHeat.WeakLp.Input
import StableHeat.WeakLp.Maximal
import StableHeat.WeakLp.Layer

/-! Two inequalities of (weakLp), with explicit constants depending
only on α, for predictable integrands dominated by z|H|. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
open SPDE
variable {H : Density Ω} {I : ℝ → Ω → ℝ}

theorem controlled_process (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (h : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) :
    ∃ I, IntegralOn N F T I := by
  obtain ⟨I,hI⟩ := (finite_cost ha h hi hf hb).process N hT (fun _ _ hp => ite_eq_right hp)
  refine ⟨I,hI.cadlag,fun s hs => ?_⟩
  have he := hI.fixed s hs
  rw [segment_iterate _ le_rfl hs.2] at he
  exact he

theorem IntegralOn.tail (hI : IntegralOn N F T I) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (h : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    P.real {w | v < peak I T w} ≤ min 1 (4^a*v^(-a)*(inputPower P a T H).toReal) := by
  refine le_min measureReal_le_one ?_
  have hu := hI.maximal hT (finite_cost ha h hi hf hb) hv
    (scaled_cost ha h hi hf hb (by positivity))
  rw [div_rpow (by norm_num : (0:ℝ) ≤ 4) hv.le,div_eq_mul_inv,← rpow_neg hv.le] at hu
  exact hu

theorem IntegralOn.mean (hI : IntegralOn N F T I) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (h : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) :
    Integrable (peak I T) P ∧
      (∫ w, peak I T w ∂P) ≤ (1+4^a/(a-1))*(inputPower P a T H).toReal^(1/a) := by
  have hc := tail_mean ha.1 (by positivity : 0 ≤ (4:ℝ)^a) ENNReal.toReal_nonneg
    ((hI.peak_measurable hT).mono (ℱ.le T) le_rfl) (peak_nonneg I T)
    (fun v hv => (hI.tail ha hT h hi hf hb hv).trans (min_le_right _ _))
  exact ⟨hc.int,hc.le⟩

end StableHeat.Poisson
