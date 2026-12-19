import checks.DetectionTime

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable (W : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include W


lemma entropy_int (G : Bounded ℱ τ) (hb : 0 ≤ b) :
    Integrable (fun w => Tangent.trunc b (Mₜ (τ w) w / m₀)) P := by
  have hi := ((endpoint W).stopped_int G).div_const m₀
  refine ((hi.const_mul (b+1)).add (integrable_const (1/exp 1))).mono'
    ((Tangent.continuous b).comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards [H.order] with w ho
  rw [Real.norm_eq_abs]
  exact Tangent.abs_bound hb (div_nonneg
    (sub_nonneg.mpr (mass_le (ho _ (G.mem w)))) W.positive.le)

lemma jensen (G : Bounded ℱ τ) (hb : 0 ≤ b) :
    (∫ w, Tangent.trunc b (Mₜ (τ w) w / m₀) ∂P) ≤
      ∫ w, Tangent.trunc b (Mₜ 1 w / m₀) ∂P := by
  have he := integral_mono_ae (entropy_int W G hb) integrable_condExp (conditional_jensen W G hb)
  rwa [integral_condExp G.stop.measurableSpace_le] at he

lemma pay_on_hit (hk : k ≤ b) :
    ∀ᵐ w ∂P, first Mₜ (exp k*m₀) w ≤ ↑(1:ℝ) →
      k * (Mₜ (clipped Mₜ (exp k*m₀) w) w / m₀) ≤
        Tangent.trunc b (Mₜ (clipped Mₜ (exp k*m₀) w) w / m₀) := by
  filter_upwards [(endpoint W).right] with w h he
  exact Tangent.after hk ((le_div_iff₀ W.positive).mpr (boundary h he))

lemma hit_payment (h₀ : 0 < k) (hk : k ≤ b) :
    k * (Q₀).real {w | first Mₜ (exp k*m₀) w ≤ ↑(1:ℝ)} ≤
      (∫ w, Tangent.trunc b (Mₜ (clipped Mₜ (exp k*m₀) w) w / m₀) ∂P) + 1 / exp 1 := by
  let E := {w | first Mₜ (exp k*m₀) w ≤ ↑(1:ℝ)}
  let σ := clipped Mₜ (exp k*m₀)
  have G : Bounded ℱ σ := bounded H _
  have hm := hit_read H (exp k*m₀)
  have hm' : MeasurableSet E := G.stop.measurableSpace_le _ hm
  have hi := (((endpoint W).stopped_int G).div_const m₀).indicator hm'
  have hb := (h₀.trans_le hk).le
  have hj := (entropy_int W G hb).add (integrable_const (1/exp 1))
  rw [stopped_density W G hm,← integral_indicator hm',← integral_const_mul]
  refine le_trans (integral_mono_ae (hi.const_mul k) hj ?_) ?_
  · filter_upwards [H.order,pay_on_hit W hk] with w ho hp
    simp only [Pi.add_apply]
    by_cases he : w ∈ E
    · rw [indicator_of_mem he]
      exact (hp he).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem he,mul_zero]
    have hl := Tangent.lower hb (div_nonneg
      (sub_nonneg.mpr (mass_le (ho _ (G.mem w)))) W.positive.le)
    rw [neg_div] at hl
    exact neg_le_iff_add_nonneg.mp hl
  rw [integral_add' (entropy_int W G hb) (integrable_const _),integral_const,probReal_univ,one_smul]

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.entropy_int
#print axioms StableHeat.Growth.SourceStop.jensen
#print axioms StableHeat.Growth.SourceStop.pay_on_hit
#print axioms StableHeat.Growth.SourceStop.hit_payment

