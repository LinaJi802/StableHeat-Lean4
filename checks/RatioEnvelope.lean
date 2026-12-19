import checks.LogRatio

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Exact integration of the quadratic majorant over all positive marks.
The spatial weight may be unbounded. -/
variable {A : ℝ → ℝ} {m : ℝ}

def quadKernel (D : ℝ) : Kernel := fun _ x z => quadratic (x/D*z)

lemma quad_sites (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (quadKernel D) y = star a D V f g y * quadConstant a := by
  filter_upwards [S.order] with y hy
  exact (quad_scaled ha (div_nonneg (dx_nn S ha hv hy) hD.le)).2

lemma quad_weight (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D)
    (hA : Measurable A) (hn : ∀ y, 0 ≤ A y)
    (hi : Integrable (fun y => A y * star a D V f g y)) :
    Integrable (scaledField a V f g A (quadKernel D)) (marks a) ∧
    (∫ q, scaledField a V f g A (quadKernel D) q ∂marks a) =
      (∫ y, A y * star a D V f g y) * quadConstant a := by
  have hs := quad_sites S ha hv hD
  have hk : Integrable (scaledField a V f g A (quadKernel D)) (marks a) := by
    refine weighted_int (B := fun y => star a D V f g y * quadConstant a)
      (mark_field S hv a ?_) hA hn ?_ ?_
    · unfold quadKernel quadratic; fun_prop
    · exact (hi.mul_const _).congr (ae_of_all _ fun _ => mul_assoc _ _ _)
    filter_upwards [S.order,hs] with y hy he
    have hn' := div_nonneg (dx_nn S ha hv hy) hD.le
    exact ⟨(quad_scaled ha hn').1,(Levy.ae_pos a).mono fun _ hz =>
      quad_nn (mul_nonneg hn' hz.le),he.le⟩
  have hh := weighted_eq hk 1
  simp only [weighted,one_mul] at hh
  refine ⟨hk,hh.trans ?_⟩
  rw [← integral_mul_const]
  exact integral_congr_ae (hs.mono fun y hy => by dsimp only; rw [hy,mul_assoc])

def envelope (A : ℝ → ℝ) (m y : ℝ) := 2*((A y)^2+m^2)

lemma envelope_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hA : Measurable A) (hi : Data (fun y => (V y)^a * (A y)^2)) (m) :
    Integrable (fun y => envelope A m y * star a D V f g y) := by
  have h₁ := star_weight S ha hv hD (hA.pow_const 2) (fun y => sq_nonneg _) hi
  have h₂ := (star_int S ha hv hD).const_mul (m^2)
  refine ((h₁.add h₂).const_mul 2).congr (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply,envelope]
  ring

lemma ordered_marks (S : Scene f g) (a : ℝ) :
    ∀ᵐ q ∂marks a, g q.1 ≤ f q.1 ∧ 0 < q.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.order,
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with q h j
  exact ⟨h,j⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.quad_weight
#print axioms StableHeat.Growth.Sampling.envelope_int
#print axioms StableHeat.Growth.Sampling.ordered_marks

