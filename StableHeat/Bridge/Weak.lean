import StableHeat.Bridge.Estimate

/-! The common-noise stochastic equation on each deterministic interval. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


lemma small_real {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
  have ht : min ε 1 ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  exact ⟨_,ENNReal.toReal_pos (ne_of_gt (lt_min he zero_lt_one)) ht,
    (ENNReal.ofReal_toReal ht).trans_le (min_le_left _ _)⟩

def source {Ω : Type*} (a : ℝ) (u : Density Ω) (f : ℝ → ℝ) (s t : ℝ) (w : Ω) :=
  shape a s t f (panel u w)

namespace Run
variable (R : Run a μ d)

lemma raw_equation (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    IsIntegral (rain a) (∀ x, 0 ≤ f x) s t (R.input s t f ∘ back a)
      (R.rawOutput s t f ∘ back a) := by
  have hμ := completion_preserves (dist a)
  have hν := hμ.prod (MeasurePreserving.id (intensity a))
  have hm := (R.input_known s t hf.bb.meas).meas
  have hi := R.input_int hs t hf.bb
  have hx := R.output_meas hs hst hf
  have hj := R.output_int hs hst hf
  refine Poisson.closed hst (hm.comp hν.measurable)
    ((hν.integrable_comp hi.1).mpr hi) (hx.comp hμ.measurable)
    ((hμ.integrable_comp hj.1).mpr hj) ?_
  intro ε he
  obtain ⟨r,hr,hr'⟩ := small_real he
  obtain ⟨G,hG,hp,hg,hy⟩ := R.close_output hs hst hf hr
  have hpull : Plan a (F a) t s (G ∘ back a) := hG.pull (Joint.adapted a)
  obtain ⟨Z,V,hZ⟩ := hpull.realize_sign (rain a) (b := ∀ x, 0 ≤ f x) (fun hb _ => hp hb _)
  refine ⟨_,_,_,hZ,?_,?_⟩
  · refine le_trans ?_ (hg.trans hr')
    exact (hν.lintegral_comp
      (toll_cont.measurable.comp (hm.sub hG.measurable)).ennreal_ofReal).le
  · refine le_trans ?_ (hy.trans hr')
    refine Eq.le (Eq.trans ?_ (hμ.lintegral_comp (hx.sub (payment_meas hG)).eNorm))
    exact lintegral_congr_ae ((elementary_pay hZ).mono fun w hw =>
      congrArg (fun z => ‖R.rawOutput s t f (back a w)-z‖ₑ) hw)

theorem weak (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    IsIntegral (rain a) (∀ x, 0 ≤ f x) s t (source a R.field f s t)
      (output R.state f s t) := by
  obtain ⟨e⟩ := R.raw_equation hs hst hf
  refine ⟨⟨_,_,_,e.simple,e.fieldLimit,e.fieldDom,?_,e.dom⟩⟩
  filter_upwards [R.output_eq hs hst hf,e.limit] with w hw he
  rwa [hw]

end Run
end StableHeat.Joint

