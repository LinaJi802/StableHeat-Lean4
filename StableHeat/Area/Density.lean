import StableHeat.Area.Cauchy

/-! The cutoff density laws converge although the L¹ random variables fail the Cauchy criterion on the given noise space. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Joint hiding dist
open Counting
variable [IsProbabilityMeasure P] (R : Rain a P ℱ) {T : ℝ}

def field (μ : State) (T d : ℝ) (w : Ω) := pack T (panel (R.field d μ) w)

lemma field_meas (μ T d) : Measurable (field R μ T d) :=
  pack_meas _ (mpanel (R.field_pred _ _))

lemma field_law (μ T d) : P.map (field R μ T d) = (R.law μ T d : Measure (Lone T)) := rfl

lemma strip_le (hT : 3 ≤ T) : strip 3 ≤ strip T :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hT)) le_rfl

omit m [IsProbabilityMeasure P] in
lemma field_bound {u v : Density Ω} {w : Ω} (hT : 3 ≤ T)
    (hu : Integrable (panel u w) (strip T)) (hv : Integrable (panel v w) (strip T)) :
    |readArea u w - readArea v w| ≤
      dist (pack T (panel u w)) (pack T (panel v w)) := by
  have he := strip_le hT
  have h := test_gap (hu.mono_measure he) (hv.mono_measure he) mwindow window_le
  rw [one_mul] at h
  rw [pack_dist hu hv]
  exact h.trans (integral_mono_measure he (ae_of_all _ fun _ => abs_nonneg _) (hu.sub hv).abs)

lemma area_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (he : 0 < e) (hT : 3 ≤ T) (μ) :
    ∀ᵐ w ∂P, |area (R.path d μ) w - area (R.path e μ) w| ≤
      dist (field R μ T d w) (field R μ T e w) := by
  have h := R.regular ha hd μ
  have k := R.regular ha he μ
  filter_upwards [h.finite T,k.finite T,
    area_field h.predictable h.nonneg h.represents (h.finite 3),
    area_field k.predictable k.nonneg k.represents (k.finite 3)] with w hu hv hx hy
  rw [← hx,← hy]
  exact field_bound hT hu hv

theorem density_not_cauchy (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hμ : μ ≠ 0) (hT : 3 ≤ T) : ¬ CauchyInProbability P (field R μ T) := by
  intro h
  apply mass_not_cauchy R ha hl hμ
  intro ε hε η hη
  obtain ⟨r,hr,h⟩ := h ε hε η hη
  refine ⟨r,hr,fun d hd e he => lt_of_le_of_lt ?_ (h d hd e he)⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [area_le R ha hd.1 he.1 hT μ] with w hw hh
  exact (show ε < dist _ _ from hh).trans_le ((Real.dist_eq _ _).trans_le hw)

theorem density_no_limit (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hμ : μ ≠ 0) (hT : 3 ≤ T) (g : Ω → Lone T) :
    ¬ TendstoInMeasure P (field R μ T) (𝓝[>] (0:ℝ)) g :=
  fun h => density_not_cauchy R ha hl hμ hT (cauchy_of_tendsto h)

theorem convergence_in_law_only (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a) (hμ : 0 < mass μ) :
    ∃ X u, ∃ h : Solves (toRain (rain a)) μ X u, ∀ T ≥ 3,
      Tendsto (R.law μ T) (𝓝[>] 0) (𝓝 (densityLaw (Q a) T u (mpanel h.predictable))) ∧
      ¬ CauchyInProbability P (field R μ T) := by
  obtain ⟨_,X,u,h,H⟩ := regularization R ha μ
  have hl := (critical_regimes ha).2.mpr hc
  have hn : μ ≠ 0 := fun he => hμ.ne' ((mass_zero _).mpr he)
  exact ⟨X,u,h,fun T hT => ⟨(H T).2,density_not_cauchy R ha hl hn hT⟩⟩

end StableHeat.Area

