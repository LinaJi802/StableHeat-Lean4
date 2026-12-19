import StableHeat.Factor.Meter

/-! Composition with bounded monotone functions of an increasing time primitive. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


structure Gauge (F f : ℝ → ℝ) : Prop where
  cont : Continuous F
  rate : Measurable f
  deriv : ∀ x ≥ 0, HasDerivAt F (f x) x
  bound : ∃ C ≥ 0, ∀ x ≥ 0, |F x| ≤ C
  grad : ∃ D ≥ 0, ∀ x ≥ 0, |f x| ≤ D
  sign : (∀ x ≥ 0, 0 ≤ f x) ∨ (∀ x ≥ 0, f x ≤ 0)

namespace Gauge

lemma apply (h : Gauge F f) (hg : Scalar s t G g) (hst : s ≤ t)
    (hn : ∀ r ∈ Icc s t, 0 ≤ G r) :
    Scalar s t (fun r => F (G r)) (fun r => f (G r)*g r) := by
  obtain ⟨D,hd,hD⟩ := h.grad
  have hl : LipschitzOnWith ⟨D,hd⟩ F (Ici 0) :=
    (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ hx => (h.deriv _ hx).differentiableAt) (fun x hx => by
        rw [(h.deriv x hx).deriv]
        exact_mod_cast (show ‖f x‖ ≤ D by rw [Real.norm_eq_abs]; exact hD _ hx))
  refine ⟨hl.comp_absolutelyContinuousOnInterval (by rw [uIcc_of_le hst]; exact hn) hg.ac,?_⟩
  filter_upwards [hg.diff,ae_restrict_mem measurableSet_Ioo] with r hr he
  exact (h.deriv _ (hn r (Ioo_subset_Icc_self he))).comp r hr

lemma variation (h : Gauge F f) (hg : Scalar s t G g) (hst : s ≤ t)
    (hn : ∀ r ∈ Icc s t, 0 ≤ G r) (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ g r)
    (hc : ∀ x ≥ 0, |F x| ≤ C) : (∫ r in Ioc s t, |f (G r)*g r|) ≤ C+C := by
  have he := (h.apply hg hst hn).integral hst
  have hb := (abs_sub (F (G t)) (F (G s))).trans
    (add_le_add (hc _ (hn t ⟨hst,le_rfl⟩)) (hc _ (hn s ⟨le_rfl,hst⟩)))
  rw [← he] at hb
  rcases h.sign with h₁|h₁
  · refine (integral_congr_ae ?_).trans_le ((le_abs_self _).trans hb)
    filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with r hr hm
    exact abs_of_nonneg (mul_nonneg (h₁ _ (hn r (Ioc_subset_Icc_self hm))) hr)
  · refine (integral_congr_ae (g := fun r => -(f (G r)*g r)) ?_).trans_le ?_
    · filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with r hr hm
      exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (h₁ _ (hn r (Ioc_subset_Icc_self hm))) hr)
    · rw [integral_neg]
      exact (neg_le_abs _).trans hb

end Gauge

lemma Meter.adjust (h : Meter P ℱ s t A) (hg : Gauge F f) :
    Multiplier P ℱ s t (fun w => F (accumulated s A w))
      (fun w => f (accumulated s A w)*A w) := by
  obtain ⟨C,hc,hC⟩ := hg.bound
  have hm := accumulated_meas h.past.meas s
  refine ⟨hg.cont.measurable.comp hm,fun _ _ => hg.cont.measurable.comp (h.past.integral s _),
    fun _ _ => (hg.rate.comp (h.past.integral s _)).mul (h.past.read _),
    ⟨C,hc,h.paths.mono fun _ hh r hr => hC _ (hh.2.1 r hr)⟩,
    ⟨C+C,(hg.rate.comp hm).mul h.past.meas,?_⟩,?_⟩
  · filter_upwards [h.paths] with ω hw
    exact ⟨(hg.apply hw.1 h.le hw.2.1).int h.le,hg.variation hw.1 h.le hw.2.1 hw.2.2 hC⟩
  · exact h.paths.mono fun _ hw => hg.apply hw.1 h.le hw.2.1

def live (s : ℝ) (J : Ω × ℝ → ℝ) (w : Ω × ℝ) := exp (-accumulated s J w)
lemma live_mul (h : Meter P ℱ s t A) :
    Multiplier P ℱ s t (live s A) (fun w => -live s A w*A w) := by
  have hu (x : ℝ) (hx : 0 ≤ x) : |exp (-x)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr hx
  refine h.adjust (F := fun x => exp (-x)) (f := fun x => -exp (-x))
    ⟨by fun_prop,by fun_prop,fun x _ => ?_,⟨1,zero_le_one,hu⟩,
      ⟨1,zero_le_one,fun x hx => by rw [abs_neg]; exact hu x hx⟩,Or.inr fun x _ =>
      neg_nonpos.mpr (exp_pos _).le⟩
  simpa using (hasDerivAt_id' x).neg.exp

omit [IsProbabilityMeasure P] in
lemma Multiplier.on (h : Multiplier P ℱ s t B B') (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    Multiplier P ℱ a b B B' := by
  obtain ⟨C,hc,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := h.variation
  have hs := Icc_subset_Icc ha hb
  have ht := Ioc_subset_Ioc ha hb
  refine ⟨h.meas,fun _ hr => h.read _ (hs hr),fun _ hr => h.rate _ (hs hr),
    ⟨C,hc,hC.mono fun _ hw _ hr => hw _ (hs hr)⟩,⟨D,hD.meas,?_⟩,
    h.evolve.mono fun _ hw => hw.on ha hab hb⟩
  filter_upwards [hD.path] with ω hw
  exact ⟨hw.1.mono_set ht,(setIntegral_mono_set hw.1.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hr => ht hr)).trans hw.2⟩

omit m in
@[simp] lemma acc_start (s) (A : Ω × ℝ → ℝ) (ω) : accumulated s A (ω,s) = 0 := by simp [accumulated]
omit m in
@[simp] lemma live_start (s) (A : Ω × ℝ → ℝ) (ω) : live s A (ω,s) = 1 := by simp [live]

lemma Meter.expense (h : Meter P ℱ s t A) :
    ∀ᵐ ω ∂P, (∫ r in Ioc s t, live s A (ω,r)*A (ω,r)) = 1-live s A (ω,t) := by
  filter_upwards [(live_mul h).evolve] with ω hw
  have he := hw.integral h.le
  simp only [neg_mul,integral_neg,live_start] at he
  linarith

end StableHeat.Growth
