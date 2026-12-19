import checks.CompensatedReward


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

variable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
  (hv : Moving T F (sourcePower a F)) (hm : Measurable (uncurry F))
  (hn : ∀ r x, 0 ≤ F r x) (hB : ∀ r x, |F r x| ≤ b)
include ha hd hv hm hn hB

lemma noise_terms (ht : t ∈ Icc 0 T) :
    Integrable (sumN (post a d μ t F)) (base a) ∧
    Integrable (price a (pre a d μ t F)) (base a) ∧
    ∀ᵐ ω ∂base a, Integrable (post a d μ t F ω) (N ω) ∧
      Integrable (pre a d μ t F ω) (intensity a) := by
  have hi := pre_int ha hd μ ht.1 hm hn hB
  obtain ⟨hs,hv',_⟩ := mecke ha hd μ (restrict_test hv ht.2) hm hi
  have hp : Integrable (price a (pre a d μ t F)) (base a) := hi.integral_prod_left
  refine ⟨?_,hp,hs.and hi.prod_right_ae⟩
  refine (hv'.add hp).congr (ae_of_all _ fun ω => ?_)
  rw [Pi.add_apply,noiseTerm,sub_add_cancel]

theorem noise_on (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, noiseTerm a d μ t F ω ∂base a) =
      ∫ ω in A, noiseTerm a d μ s F ω ∂base a := by
  obtain ⟨i₁,i₂,i₃⟩ := noise_terms ha hd μ hv hm hn hB ⟨hs,hst.trans ht⟩
  obtain ⟨j₁,j₂,j₃⟩ := noise_terms ha hd μ hv hm hn hB ⟨hs.trans hst,ht⟩
  have he : (∫ ω in A, sumN (post a d μ t F) ω - sumN (post a d μ s F) ω ∂base a) =
      ∫ ω in A, price a (pre a d μ t F) ω - price a (pre a d μ s F) ω ∂base a := by
    refine (integral_congr_ae ?_).trans
      ((sum_price ha hd μ hv hm hn hB hs hst ht hA).trans (integral_congr_ae ?_))
    · filter_upwards [ae_restrict_of_ae i₃,ae_restrict_of_ae j₃] with ω hi hj
      exact (integral_sub hj.1 hi.1).symm
    filter_upwards [ae_restrict_of_ae i₃,ae_restrict_of_ae j₃] with ω hi hj
    exact integral_sub hj.2 hi.2
  rw [integral_sub j₁.integrableOn i₁.integrableOn,
    integral_sub j₂.integrableOn i₂.integrableOn] at he
  unfold noiseTerm
  rw [integral_sub j₁.integrableOn j₂.integrableOn,
    integral_sub i₁.integrableOn i₂.integrableOn]
  linarith only [he]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.noise_terms
#print axioms StableHeat.Cut.Laplace.noise_on

