import StableHeat.Area.Track

/-! A common positive separation level for the integrated masses and their approximations. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Joint Cloud Loeb Poisson
variable [IsProbabilityMeasure P] {g : Ω → ℝ} {D E : ℕ → ℝ}

lemma level (he : 0 < P.real {w | f w ≠ g w}) :
    ∃ ξ > 0, ξ < P.real {w | ξ < |f w - g w|} := by
  have h₀ : ∃ n, 0 < P.real {w | mesh n < |f w - g w|} := by
    by_contra! hn
    have hh (n) : ∀ᵐ w ∂P, |f w-g w| ≤ mesh n := by
      rw [ae_iff]
      simpa only [not_le] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (hn n) measureReal_nonneg)
    have h₁ : f =ᵐ[P] g := by
      filter_upwards [ae_all_iff.mpr hh] with w hw
      have hu := ge_of_tendsto' (mesh_limit.mono_right nhdsWithin_le_nhds) hw
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)
    exact he.ne' ((measureReal_eq_zero_iff (measure_ne_top P _)).mpr (ae_iff.mp h₁))
  obtain ⟨n,hn⟩ := h₀
  let r := P.real {w | mesh n < |f w-g w|}
  refine ⟨min (mesh n) (r/2),lt_min (mesh_pos _) (half_pos hn),?_⟩
  have ht : min (mesh n) (r/2) < r := (min_le_right _ _).trans_lt (half_lt_self hn)
  refine ht.trans_le (measureReal_mono (s₁ := {w | mesh n < |f w-g w|}) ?_)
  exact fun _ h => (min_le_left (mesh n) (r/2)).trans_lt h

def apart (a : ℝ) (μ : State) (d e ξ : ℝ) :=
  {w | ξ < |cutoff a μ d w - cutoff a μ e w|}

lemma mapart (a μ d e ξ) : MeasurableSet (apart a μ d e ξ) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((mcutoff a μ d).sub (mcutoff a μ e)))

lemma persist (R : Run a μ D) (S : Run a μ E)
    (h : ξ < (Q a).real {w | ξ < |area R.state w - area S.state w|}) :
    ∀ᶠ n in Loeb.L, ξ < (base a).real (apart a μ (D n) (E n) ξ) := by
  let A := fun n => apart a μ (D n) (E n) ξ
  have hm n : MeasurableSet (A n) := mapart ..
  have hh : MeasurePreserving (back a) (Q a) (dist a) := completion_preserves _
  refine (event_real (base a) hm).eventually (lt_mem_nhds ?_)
  rw [← show (Q a).real (back a ⁻¹' ev A) = (Loeb.law (base a)).real (ev A) from
    hh.measureReal_preimage (mev hm).nullMeasurableSet]
  refine h.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [track R,track S] with w hw hk hlt
  exact (hw.sub hk).abs.eventually (lt_mem_nhds hlt)

theorem persist_both (R : Run a μ D) (S : Run a μ E)
    (he : 0 < (Q a).real {w | mass (R.state (7/4) w) ≠ mass (S.state (7/4) w)}) :
    ∃ ξ > 0, ξ < (Q a).real {w | ξ < |area R.state w - area S.state w|} ∧
      ∀ᶠ n in Loeb.L, ξ < (base a).real (apart a μ (D n) (E n) ξ) := by
  obtain ⟨ξ,hξ,h⟩ := level (integrated_gap (fair R.solution R.ha R.state_joint)
    (fair S.solution S.ha S.state_joint) he)
  exact ⟨ξ,hξ,h,persist R S h⟩

end StableHeat.Area

