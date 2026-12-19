import checks.InsertionValue

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


open Function

lemma pre_bound (hn : ∀ t x, 0 ≤ F t x) (a d μ T ω p) :
    ‖pre a d μ T F ω p‖ ≤ reward a d μ 0 T F ω p := by
  have hp : 0 ≤ reward a d μ 0 T F ω p := by
    unfold reward
    split
    · exact mul_nonneg (size_nn _ _ _ _ _) (hn _ _)
    · exact le_rfl
  rw [pre,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (transform_bound (hn _) _)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp)))]
  linarith only [add_one_le_exp (-reward a d μ 0 T F ω p)]

lemma pre_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T)
    (hm : Measurable (uncurry F)) (hn : ∀ t x, 0 ≤ F t x)
    (hB : ∀ r x, |F r x| ≤ b) :
    Integrable (uncurry (pre a d μ T F)) ((base a).prod (intensity a)) :=
  (reward_int ha hd μ le_rfl hT hm hB).mono' (mpre _ _ _ _ hm).aestronglyMeasurable
    (ae_of_all _ fun _ => pre_bound hn _ _ _ _ _ _)

def noiseTerm (a d : ℝ) (μ : State) (T : ℝ) (F : ℝ → ℝ → ℝ) (ω : World) :=
  sumN (post a d μ T F) ω - price a (pre a d μ T F) ω

/-- Compensation of the actual post-jump sum, by the exact insertion formula.
In particular no estimate for positive exponential moments of jump sizes is used. -/
theorem mecke (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hv : Moving T F G)
    (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry (pre a d μ T F)) ((base a).prod (intensity a))) :
    (∀ᵐ ω ∂base a, Integrable (post a d μ T F ω) (N ω)) ∧
    Integrable (noiseTerm a d μ T F) (base a) ∧
    (∫ ω, noiseTerm a d μ T F ω ∂base a) = 0 := by
  have hz : ∀ᵐ p ∂intensity a, 0 ≤ p.2.2 := by
    have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_pos a)
    exact Measure.quasiMeasurePreserving_snd.ae (he.mono fun _ h => h.le)
  have he : (fun p : World × Mark => post a d μ T F (mark a p.1 p.2) p.2)
      =ᵐ[(base a).prod (intensity a)] uncurry (pre a d μ T F) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good ha hd μ),
      Measure.quasiMeasurePreserving_snd.ae hz] with p hw hp
    exact insert_value (zero_lt_one.trans ha.1) hd.le hw hv hp
  obtain ⟨hu,hs,hv⟩ := integral_transfer (intensity a) (mpost a d μ T hm) (hi.congr he.symm)
  have hj : Integrable (price a (pre a d μ T F)) (base a) := hi.integral_prod_left
  refine ⟨hu,hs.sub hj,?_⟩
  rw [integral_congr_ae he,integral_prod _ hi] at hv
  unfold noiseTerm sumN price
  exact (integral_sub hs hj).trans (sub_eq_zero.mpr hv)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.mecke

