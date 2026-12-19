import StableHeat.Heat.PointLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

variable {a η L s : ℝ}

lemma integral_le_extended {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {f : Ω → ℝ}
    (h : 0 ≤ᵐ[m] f) :
    ENNReal.ofReal (∫ w, f w ∂m) ≤ ∫⁻ w, ENNReal.ofReal (f w) ∂m := by
  by_cases i : Integrable f m
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal i h)
  · simp [integral_undef i]

/-- Spatial integration commutes with heat propagation of a positive test.
No spatial integrability hypothesis is needed for this identity. -/
lemma heat_mass {f : ℝ → ℝ} (h : Data f) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (P s f x)) = ∫⁻ x, ENNReal.ofReal (f x) := by
  have e (x : ℝ) : ENNReal.ofReal (P s f x) =
      ∫⁻ y, ENNReal.ofReal (f (x+√s*y)) ∂Form.m :=
    ofReal_integral_eq_lintegral_ofReal (h.integral s x) (ae_of_all _ fun y => h.nn _)
  simp_rw [e]
  rw [lintegral_lintegral_swap]
  · simp_rw [show ∀ y : ℝ, (∫⁻ x, ENNReal.ofReal (f (x+√s*y))) =
      ∫⁻ x, ENNReal.ofReal (f x) from fun y =>
        lintegral_add_right_eq_self (fun x => ENNReal.ofReal (f x)) (√s*y)]
    simp
  · exact (h.meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))).ennreal_ofReal.aemeasurable

lemma point_at (hη : 0 < η) (hs : 0 ≤ s) (L x : ℝ) :
    P s (point L η) x = L*K (s+η) x := by
  unfold point
  rw [P_scale]
  simpa using congrArg (L * ·) (P_K hs hη x 0)

/-- The mass loss is bounded by the time integral of the absorption. -/
lemma loss_le {f : ℝ → ℝ} (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal |P s f x - functionV a f s x|) ≤
      ∫⁻ r in Ioc 0 s, ∫⁻ y, ENNReal.ofReal (functionV a f r y ^ a) := by
  have ha' := zero_le_one.trans ha.1.le
  have hm : Measurable (uncurry (fun r y => functionV a f r y ^ a)) :=
    (h.mild ha).meas.pow_const a
  have hd (r) : Data (fun y => functionV a f r y ^ a) :=
    ⟨(h.sol ha r).pow ha' (h.sol ha r).nn,fun y => rpow_nonneg ((h.sol ha r).nn y) _⟩
  let D (x r : ℝ) := P (s-r) (fun y => functionV a f r y ^ a) x
  have md : Measurable (uncurry D) :=
    param_P (F := fun z : ℝ × ℝ => fun y => functionV a f z.2 y ^ a)
      (measurable_const.sub measurable_snd) measurable_fst
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc
    _ ≤ ∫⁻ x, ∫⁻ r in Ioc 0 s, ENNReal.ofReal (D x r) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr (h.le ha _ _)),h.eqn ha,sub_sub_cancel]
      apply integral_le_extended
      exact ae_of_all _ fun r => P_nonneg (hd r).nn _ _
    _ = _ := by
      rw [lintegral_lintegral_swap md.ennreal_ofReal.aemeasurable]
      apply lintegral_congr
      intro r
      exact heat_mass (hd r) _

end Details

end Manuscript

#print axioms Manuscript.Details.heat_mass
#print axioms Manuscript.Details.loss_le

