import checks.RatioMoment

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The application to the manuscript's f₀ and to the drift of log Π.
All terms use the same tilted intensity, with no spatial truncation. -/
variable {K : ℝ}

def logPiDrift (a b D r x : ℝ) (f g φ : ℝ → ℝ) :=
  let m := ratio a D r x f g φ
  piDrift a b D r x f g φ / m -
    r * ∫ q, tilted a b D (infiniteTest a r x) f g (centered r x φ) m (correction m) q ∂marks a

def MomentAt (a b D r x : ℝ) (f g φ : ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  let m := ratio a D r x f g φ
  let A := centered r x φ
  let V := infiniteTest a r x
  let L := tilted a b D V f g A m H
  Integrable L (marks a) ∧ (∫ q, L q ∂marks a) ∈
    Icc 0 ((∫ y, envelope A m y * star a D V f g y) * quadConstant a)

theorem Confining.moments (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    MomentAt a b D r x f g φ (fun j => j^2) ∧
    MomentAt a b D r x f g φ (fun j => logShift m j ^ 2) ∧
    MomentAt a b D r x f g φ (correction m) := by
  have hm := (H.normalized S ha hr he hD).1
  have hA : Measurable (centered r x (spatial a C)) :=
    (spatial_smooth ha C).continuous.measurable.comp
      (show Measurable (coord r x) by unfold coord; fun_prop)
  have base := fun {F : ℝ → ℝ} => ratio_moment (H := F) S ha hb (infinite_data ha hr x)
    hD hA (fun _ => H.one _) (square_zoom ha hr x C) hm
  dsimp only
  refine ⟨base (by fun_prop) (fun _ _ => ⟨sq_nonneg _,le_rfl⟩),
    base (by unfold logShift; fun_prop) (fun _ h => ⟨sq_nonneg _,(log_shift_bounds hm h).1⟩),
    base (by unfold correction logShift; fun_prop) (fun _ h => (log_shift_bounds hm h).2)⟩

theorem Confining.log_drift (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let φ := spatial a C
    let m := ratio a D r x f g φ
    0 ≤ log m ∧ logPiDrift a b D r x f g φ ≤
      (K+ratioConstant a)*(1+J a D r (infiniteTest a r x) f g) - 1/4*log m := by
  have h₁ := H.damping S ha hb hr he hD hu
  have h₂ := (H.moments S ha hb hr he hD).2.2.2.1
  exact ⟨log_nonneg h₁.1,(sub_le_self _ (mul_nonneg hr.le h₂)).trans h₁.2.1⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Confining.moments
#print axioms StableHeat.Growth.Sampling.Confining.log_drift

