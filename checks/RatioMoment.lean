import checks.RatioEnvelope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! First square-integrability bound after (4.13), with the precise
compensator and an explicit constant. This includes logarithmic jumps
and the logarithm's signed compensating remainder. -/
variable {A H : ℝ → ℝ} {m : ℝ}

def increment (a D : ℝ) (V f g A : ℝ → ℝ) (m : ℝ) (q : ℝ × ℝ) :=
  shift m (A q.1) (dx a V f g q.1/D*q.2)
def tilted (a b D : ℝ) (V f g A : ℝ → ℝ) (m : ℝ) (H : ℝ → ℝ) (q : ℝ × ℝ) :=
  field a V f g (tilt b D) q * H (increment a D V f g A m q)

lemma increment_meas (S : Scene f g) (hv : Data V) (hA : Measurable A) (a D m) :
    Measurable (increment a D V f g A m) := by
  have hx : Measurable (fun q : ℝ × ℝ => dx a V f g q.1) := (mark_meas S hv a).snd.fst
  unfold increment shift
  fun_prop

theorem ratio_moment (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) (hA : Measurable A) (ho : ∀ y, 1 ≤ A y)
    (hi : Data (fun y => (V y)^a * (A y)^2)) (hm : 1 ≤ m)
    (hH : Measurable H) (hp : ∀ j, 1 ≤ m+j → H j ∈ Icc 0 (j^2)) :
    Integrable (tilted a b D V f g A m H) (marks a) ∧
    (∫ q, tilted a b D V f g A m H q ∂marks a) ∈
      Icc 0 ((∫ y, envelope A m y * star a D V f g y) * quadConstant a) := by
  have hme : Measurable (envelope A m) := by unfold envelope; fun_prop
  have hne (y) : 0 ≤ envelope A m y := by unfold envelope; positivity
  obtain ⟨hk,he⟩ := quad_weight S ha hv hD hme hne (envelope_int S ha hv hD hA hi m)
  have ht : Measurable (field a V f g (tilt b D)) := by
    refine mark_field S hv a ?_
    unfold tilt boost; fun_prop
  have hh : Measurable (tilted a b D V f g A m H) :=
    ht.mul (hH.comp (increment_meas S hv hA a D m))
  have hq : ∀ᵐ q ∂marks a, tilted a b D V f g A m H q ∈
      Icc 0 (scaledField a V f g (envelope A m) (quadKernel D) q) := by
    filter_upwards [ordered_marks S a] with q hy
    have hx := dx_nn S ha hv hy.1
    have hn := mul_nonneg (div_nonneg hx hD.le) hy.2.le
    have ht' := tilt_range hb hD (bg_nn S hv a q.1) hx hy.2.le
    have hv' := hp _ (shift_one hm (ho q.1) hn)
    exact ⟨mul_nonneg ht'.1 hv'.1,(mul_le_mul_of_nonneg_left hv'.2 ht'.1).trans
      (shift_bound hn ht'.2 m (A q.1))⟩
  have hj := hk.mono' hh.aestronglyMeasurable (hq.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  exact ⟨hj,integral_nonneg_of_ae (hq.mono fun _ h => h.1),
    (integral_mono_ae hj hk (hq.mono fun _ h => h.2)).trans_eq he⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.increment_meas
#print axioms StableHeat.Growth.Sampling.ratio_moment

