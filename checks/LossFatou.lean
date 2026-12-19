import checks.ExpectedLoss
import checks.TransitMean

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}

def AtPoints (P : Measure Ω) (N : Noise a P ℱ) (s t : ℝ) (F : Edges Ω) (J : Fee Ω) :=
  ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc s t → N.N w {p} ≠ 0 →
    Tendsto (fun n => termAt (F w) n s t p.1) atTop (𝓝 (J (w,p)))

theorem loss_fatou (hs : 0 ≤ s) (hst : s ≤ t) (hw : Weight ℱ P s W)
    (hn : ∀ w, 0 ≤ W w) (hF : ∀ᵐ w ∂P, Fine s t (F w))
    (hm : MarkReal ℱ J) (hL : AtPoints P N s t F J)
    (hi : ∀ n, Integrable (aggregate W F n s t) P)
    (hb : ∀ n, (∫ w, aggregate W F n s t w ∂P) ≤ q n)
    (hl : Tendsto q atTop (𝓝 b)) :
    0 ≤ b ∧ (∫⁻ z, ENNReal.ofReal (W z.1 * J z) ∂roll P a s t) ≤ ENNReal.ofReal b := by
  let K := fun z : Ω × Mark => (if s < z.2.1 then W z.1 else 0) * J z
  have hk : MarkReal ℱ K := (MarkReal.gate hw.past).mul hm
  have he : (fun z : Ω × Mark => W z.1 * J z) =ᵐ[roll P a s t] K := by
    filter_upwards [roll_time P a s t] with z hz
    simp only [K,ite_eq_left hz.1]
  have hu : ∀ᵐ w ∂P, Fine s t (fun l r => W w * F w l r) := by
    filter_upwards [hF] with w hf l r h₀ h₁ h₂
    exact mul_nonneg (hn w) (hf _ _ h₀ h₁ h₂)
  have hp (n) : ∀ᵐ w ∂P, 0 ≤ aggregate W F n s t w :=
    hu.mono fun _ hh => split_nn hst hh n
  refine ⟨ge_of_tendsto hl (.of_forall fun n =>
    (integral_nonneg_of_ae (hp n)).trans (hb n)),?_⟩
  have h₀ := interval_balance (first_balance N (hs.trans hst)) hs le_rfl hk.ofReal
  simp only [Pi.one_apply,one_mul] at h₀
  refine (lintegral_congr_ae (he.fun_comp ENNReal.ofReal)).trans_le (h₀.symm.trans_le ?_)
  have hv := lintegral_liminf_le' (u := atTop)
    (f := fun n w => ENNReal.ofReal (aggregate W F n s t w))
    (μ := P) (fun n => (hi n).aemeasurable.ennreal_ofReal)
  refine le_trans ?_ (hv.trans (le_trans (b := liminf (fun n => ENNReal.ofReal (q n)) atTop)
    (liminf_le_liminf ?_) ((ENNReal.continuous_ofReal.tendsto _).comp hl).liminf_eq.le))
  · apply lintegral_mono_ae
    filter_upwards [noise_sfinite N,N.simple_marks,hu,hL] with w hw h₁ hf hh
    refine atomic_lower h₁ hst hf (J := fun p => K (w,p)) ?_
    intro p h₂ h₃
    simp only [K,ite_eq_left h₂.1]
    exact (hh p h₂ h₃).const_mul _
  · filter_upwards with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)]
    exact ENNReal.ofReal_le_ofReal (hb n)

end Details

end Manuscript

#print axioms Manuscript.Details.loss_fatou

