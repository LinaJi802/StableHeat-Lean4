import StableHeat.Paper.Stopping

/-! Local integrability from the càdlàg mass paths and the a.e. density identity alone. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}


/-- The path, adaptedness and density conditions, without any equation. -/
structure Process (P : Measure Ω) (ℱ : Filtration ℝ m) (μ : State) (X : Path Ω)
    (u : Density Ω) : Prop where
  adapted : ∀ t ≥ 0, Measurable[ℱ t] (X t)
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X (max t 0) w)
  initial : ∀ᵐ w ∂P, X 0 w = μ
  nonneg : ∀ t w x, 0 ≤ u t w x
  predictable : Predictable ℱ u
  represents : Distribution P X u

/-- The same conditions with a density identity required only through time B. -/
structure ProcessOn (P : Measure Ω) (ℱ : Filtration ℝ m) (μ : State) (X : Path Ω)
    (u : Density Ω) (B : ℝ) : Prop where
  adapted : ∀ t ≥ 0, Measurable[ℱ t] (X t)
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X (max t 0) w)
  initial : ∀ᵐ w ∂P, X 0 w = μ
  nonneg : ∀ t w x, 0 ≤ u t w x
  predictable : Predictable ℱ u
  represents : ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))), w.2 ≤ B →
    (X w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y)

lemma Process.restrict (H : Process P ℱ μ X u) (B : ℝ) : ProcessOn P ℱ μ X u B :=
  ⟨H.adapted,H.cadlag,H.initial,H.nonneg,H.predictable,H.represents.mono fun _ hw _ => hw⟩

namespace ProcessOn
variable {B : ℝ} (H : ProcessOn P ℱ μ X u B)
include H

theorem localization [ℱ.IsComplete P] : ∃ τ, Localization P ℱ X τ := by
  classical
  let B := {w | IsCadlag (fun t => X (max t 0) w)}
  let Y := fun t => B.piecewise (X t) (fun _ => (0:State))
  have he : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
    filter_upwards [H.cadlag] with w hw
    exact fun t => piecewise_eq_of_mem _ _ _ (show w ∈ B from hw)
  have hY : ∀ t ≥ 0, Measurable[ℱ t] (Y t) := by
    intro t ht A hA
    refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (H.adapted t ht hA) ?_
    filter_upwards [he] with w hw
    simp only [mem_preimage,hw]
  have hc : ∀ w, IsCadlag (fun r => Y (max r 0) w) := by
    intro w
    by_cases hw : w ∈ B
    · simpa only [Y,piecewise_eq_of_mem _ _ _ hw] using
        (show IsCadlag (fun t => X (max t 0) w) from hw)
    · simp only [Y,piecewise_eq_of_notMem _ _ _ hw]
      exact IsCadlag.const
  obtain ⟨τ,hτ⟩ := localize P hY hc
  refine ⟨τ,hτ.stopping,hτ.bounds,hτ.increasing,hτ.exhaust,fun n => ?_⟩
  filter_upwards [he,hτ.control n] with w hw hh
  simpa only [hw] using hh

lemma panel_mass :
    ∀ᵐ w ∂P, ∀ T : ℝ, T ≤ B → Budget (strip T) (panel u w) (∫ r in Ioc 0 T, mass (X r w)) := by
  filter_upwards [H.cadlag,Measure.ae_ae_of_ae_prod H.represents] with w hc hd
  intro T hT
  have hb : Budget (spanTime T) (fun r => mass (X r w)) (∫ r in Ioc 0 T, mass (X r w)) :=
    ⟨ae_of_all _ fun _ => mass_nn _,along_mass hc le_rfl _,le_rfl⟩
  refine Budget.prod (H.predictable.section w) (ae_of_all _ fun _ => H.nonneg _ _ _) hb ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono_set volume
    (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ h => h.1)) hd] with r hm hr
  have he : Represents (X r w) (u r w) :=
    ⟨H.predictable.space _ _,H.nonneg _ _,hr (hm.2.trans hT)⟩
  exact ⟨ae_of_all _ (H.nonneg r w),he.slice.int,he.total.le⟩

lemma finite (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : t ≤ B) (hf : Test f) :
    FiniteAction P a (source a u f s t) := by
  obtain ⟨C,hC⟩ := hf.smooth.bb.bound
  refine ⟨(field_known s t a H.predictable hf.meas).meas,?_⟩
  filter_upwards [H.panel_mass] with w hw
  exact (shape_bound ha hs hf.meas hC (H.predictable.section w)
    (fun _ => H.nonneg _ _ _) (hw t ht).int).int

lemma stopped_integrable [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : t ≤ B)
    (hf : Test f) (hl : Localization P ℱ X τ) (n) :
    Integrable (fun q => toll (uncurry (integrand a u f (τ n) s t) q)) (P.prod (intensity a)) := by
  obtain ⟨C,hC⟩ := hf.smooth.bb.bound
  have hp := rpow_nonneg ((abs_nonneg _).trans (hC 0)) a
  have hm := (stopped_known s t a H.predictable hf.meas (hl.stopping n)).meas
  have hq : 0 ≤ C^a * n := mul_nonneg hp (Nat.cast_nonneg _)
  refine (Budget.uniform (toll_cont.measurable.comp hm) (fun _ => toll_nn _) hq ?_).int
  filter_upwards [H.panel_mass,hl.control n,H.cadlag] with w hw hh hc
  let T := min t (τ n w)
  have h₀ := le_min hs (hl.bounds n w).1
  have hx := shape_bound ha h₀ hf.meas hC (H.predictable.section w) (fun _ => H.nonneg _ _ _)
    (hw T ((min_le_left ..).trans ht)).int
  exact hx.bigger (mul_le_mul_of_nonneg_left
    ((hw T ((min_le_left ..).trans ht)).le.trans ((control_part hc le_rfl (min_le_right ..)).trans hh)) hp)

end ProcessOn

namespace Process
variable (H : Process P ℱ μ X u)
include H

theorem localization [ℱ.IsComplete P] : ∃ τ, Localization P ℱ X τ :=
  (H.restrict 0).localization

lemma finite (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (t) (hf : Test f) :
    FiniteAction P a (source a u f s t) :=
  (H.restrict t).finite ha hs le_rfl hf

lemma stopped_integrable [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (t)
    (hf : Test f) (hl : Localization P ℱ X τ) (n) :
    Integrable (fun q => toll (uncurry (integrand a u f (τ n) s t) q)) (P.prod (intensity a)) :=
  (H.restrict t).stopped_integrable ha hs le_rfl hf hl n

end Process
end StableHeat.Paper
