import checks.LogSpatialDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Square jump integral for the old mass at a single site. -/

def oldKernel (b D v x z : ℝ) := tilt b D v x z * (v*z)^2

lemma old_point (hb : b ∈ Icc (0:ℝ) 1) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    oldKernel b D v x z ∈ Icc 0 (pureMark v z + 4*levyFirst v (x/D) z) := by
  have hw := boost_bound hD hx hz
  have hn := mul_nonneg hv hz
  have hp := (exp_pos (-(v*z))).le
  have hu := mul_le_of_le_one_left hw.1 hb.2
  have hh := mul_le_mul (hu.trans hw.2) (damped_square hn)
    (mul_nonneg hp (sq_nonneg _)) (hw.1.trans hw.2)
  exact ⟨mul_nonneg (tilt_range hb hD hv hx hz).1 (sq_nonneg _),by
    unfold oldKernel tilt pureMark levyFirst
    linarith only [hh]⟩

lemma old_integral (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (oldKernel b D v x) (nu a) ∧
    (∫ z, oldKernel b D v x z ∂nu a) ≤ a*(a-1)*v^a + 4*(a*v^(a-1)*(x/D)) := by
  obtain ⟨hi,he⟩ := pure_exact ha hv
  obtain ⟨hj,hf⟩ := first ha hv (x/D)
  have hm : Measurable (oldKernel b D v x) := by unfold oldKernel tilt boost; fun_prop
  have hh := (Levy.ae_pos a).mono fun _ hz => old_point hb hD hv hx hz.le
  have hk := hi.add (hj.const_mul 4)
  have hl := hk.mono' hm.aestronglyMeasurable (hh.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨hl,(integral_mono_ae hl hk (hh.mono fun _ h => h.2)).trans_eq ?_⟩
  rw [integral_add' hi (hj.const_mul 4),integral_const_mul,he,hf]

def oldMajor (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) :=
  a*(a-1)*(g y * source a V y) + 4*psi a D V f g y

lemma old_sites (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, Integrable (fun z => field a V f g (oldKernel b D) (y,z)) (nu a) ∧
      (∀ᵐ z ∂nu a, 0 ≤ field a V f g (oldKernel b D) (y,z)) ∧
      bySite a V f g (oldKernel b D) y ≤ oldMajor a D V f g y := by
  filter_upwards [S.order] with y hy
  have hn := bg_nn S hv a y
  have hx := dx_nn S ha hv hy
  obtain ⟨hi,he⟩ := old_integral ha hb hD hn hx
  rw [bg_power S ha hv] at he
  exact ⟨hi,(Levy.ae_pos a).mono fun _ hz => (old_point hb hD hn hx hz.le).1,
    he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mixed ha.1 (S.low.nn y) hy (hv.nn y) hD) (by norm_num)))⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.old_point
#print axioms StableHeat.Growth.Sampling.old_integral
#print axioms StableHeat.Growth.Sampling.old_sites

