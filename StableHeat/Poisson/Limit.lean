import StableHeat.Poisson.Transform

/-! Convergence of nonnegative random variables with a bounded second moment. -/
noncomputable section
namespace StableHeat
open Set MeasureTheory Filter Real Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
  {X : Ω → ℝ} {C : ℝ}

theorem fatou_bound (hi : ∀ n, Integrable (Y n) P) (hn : ∀ n, 0 ≤ᵐ[P] Y n)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (hb : ∀ n, (∫ ω, Y n ω ∂P) ≤ C) :
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ C := by
  have hn' : 0 ≤ᵐ[P] X := by
    filter_upwards [h,ae_all_iff.mpr hn] with ω hw hw'
    exact ge_of_tendsto' hw hw'
  have hC := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  have he : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) ≤ ENNReal.ofReal C := by
    let G := fun n ω => ENNReal.ofReal (Y n ω)
    have ht : (fun ω => ENNReal.ofReal (X ω)) =ᵐ[P] fun ω => liminf (fun n => G n ω) atTop := by
      filter_upwards [h] with ω hw
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hw).liminf_eq.symm
    rw [lintegral_congr_ae ht]
    refine (lintegral_liminf_le' (f := G) (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => ?_))
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) h
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn').mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn' hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)

namespace Poisson
variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m} {s : ℝ}

theorem UnitMean.of_limit (hy : ∀ n, UnitMean P (𝓕 s) (Y n)) (hx : ∀ ω, 0 ≤ X ω)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (h₂ : ∀ n, Integrable (fun ω => (Y n ω)^2) P ∧ (∫ ω, (Y n ω)^2 ∂P) ≤ C) :
    UnitMean P (𝓕 s) X := by
  refine ⟨hx,fun A hA => ?_⟩
  have hl := ae_mono (Measure.restrict_le_self (μ := P) (s := A)) h
  obtain ⟨hi,hb⟩ := fatou_bound (P := P.restrict A) (Y := Y)
    (fun n => (hy n).integrable.integrableOn) (fun n => ae_of_all _ (hy n).1)
    hl (fun n => ((hy n).2 A hA).le)
  refine hb.antisymm ?_
  have hsub (u : ℝ) (hu : 0 < u) :
      P.real A - u*C ≤ ∫ ω in A, X ω ∂P := by
    let Z := fun n ω => min (Y n ω) u⁻¹
    have hz (n) : Integrable (Z n) P :=
      (hy n).integrable.inf (integrable_const (u⁻¹))
    have lim : Tendsto (fun n => ∫ ω in A, Z n ω ∂P) atTop
        (𝓝 (∫ ω in A, min (X ω) u⁻¹ ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => u⁻¹)
        (fun n => (hz n).integrableOn.aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => ?_) ?_
      · rw [Real.norm_eq_abs,abs_of_nonneg (le_min ((hy n).1 ω) (inv_nonneg.mpr hu.le))]
        exact min_le_right _ _
      · filter_upwards [hl] with ω hw
        exact hw.min tendsto_const_nhds
    have hmi : Integrable (fun ω => min (X ω) u⁻¹) (P.restrict A) := hi.inf (integrable_const _)
    apply le_trans _ (integral_mono hmi hi (fun _ => min_le_left _ _))
    refine ge_of_tendsto' lim fun n => ?_
    have h₁ := (h₂ n).1
    have h₃ : (∫ ω in A, (Y n ω)^2 ∂P) ≤ C :=
      (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => sq_nonneg _) h₁).trans (h₂ n).2
    have h₄ : (∫ ω in A, Y n ω ∂P) ≤ ∫ ω in A, Z n ω + u*(Y n ω)^2 ∂P := by
      apply integral_mono (hy n).integrable.integrableOn
        ((hz n).integrableOn.add (h₁.integrableOn.const_mul _))
      intro ω
      change Y n ω ≤ min (Y n ω) u⁻¹ + u*(Y n ω)^2
      rcases le_total (Y n ω) u⁻¹ with hw|hw
      · rw [min_eq_left hw]; exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right hw]
      have e : 1 ≤ Y n ω * u := (inv_le_iff_one_le_mul₀ hu).mp hw
      nlinarith [(hy n).1 ω,inv_pos.mpr hu,mul_le_mul_of_nonneg_right e ((hy n).1 ω)]
    rw [(hy n).2 _ hA,integral_add (hz n).integrableOn (h₁.integrableOn.const_mul _),
      integral_const_mul] at h₄
    linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hu.le]
  have hlim : Tendsto (fun u => P.real A - u*C) (𝓝[>] (0:ℝ)) (𝓝 (P.real A)) := by
    have e : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := P.real A)).sub (e.mul_const C)
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun u hu => hsub u hu)

end Poisson
end StableHeat
