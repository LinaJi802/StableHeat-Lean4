import checks.TiltedGrid

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}
variable {J : ℕ} {η : ℝ}

lemma GridControl.prefix (H : GridControl N μ X w c C J t x)
    (hL : L ∈ Ioc (0:ℝ) 1) (hη : 0 < η) (he : C*L^(a-1) ≤ η/2) :
    1-1/8 ≤ (biased P a (grid J) w t x).real {ω | ∀ n ≤ J,
      ledger a L x n (X t ω) ≤ η*n + allowance C (ratio a) η} := by
  have hp := H.point.prob
  exact (H.weak L hL).prefix_by_maxima hη (by norm_num : (0:ℝ) < 1/8)
    fun j hj => (H.increments L hL j hj).trans he

theorem grid_density_tight (S : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : 0 < c) (hη : 0 < η) :
    ∃ b > 0, ∃ d > 0, ∀ {J t x C}, GridControl N μ X w c C J t x →
      (biased P a (grid J) w t x).real (band a (grid J) b d w t x)ᶜ ≤ η := by
  obtain ⟨A,hA,h⟩ := half_laplace S ha
  let b := η*c/A
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,16/b,by positivity,?_⟩
  intro J t x C H
  obtain ⟨h₁,h₂,he⟩ := h H.point.hd H.point.ht.1 (grid_pos J)
  apply le_of_mul_le_mul_right _ H.point.pos
  refine (H.point.tail hb).trans ((mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans_eq he))
    hb.le).trans ?_)
  exact le_trans (le_of_eq (by unfold b; field_simp))
    (mul_le_mul_of_nonneg_left H.lower hη.le)

end StableHeat.Mix

#print axioms StableHeat.Mix.GridControl.prefix
#print axioms StableHeat.Mix.grid_density_tight

