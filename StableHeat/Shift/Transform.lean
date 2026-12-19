import StableHeat.Loeb.Projection
import StableHeat.Laws.Determining

/-! The conditional Laplace functional for bounded functions of finite intensity, with no terminal time restriction. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t r : ℝ} {A : Set World} {f g : Mark → ℝ} {F G : World → ℝ} {ω : World} {p : Mark}


structure Probe (a : ℝ) (f : Mark → ℝ) : Prop where
  meas : Measurable f
  size : ∃ C, ∀ p, |f p| ≤ C
  finite : intensity a (Function.support f) < ∞

lemma Probe.integrable (h : Probe a f) : Integrable f (intensity a) := by
  obtain ⟨C,hC⟩ := h.size
  have e := IntegrableOn.of_bound h.finite h.meas.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC p)
  have hm : MeasurableSet (Function.support f) := h.meas (measurableSet_singleton 0).compl
  simpa using e.integrable_indicator hm

lemma Probe.add (h : Probe a f) (k : Probe a g) : Probe a (fun p => f p + g p) := by
  obtain ⟨C,hC⟩ := h.size
  obtain ⟨D,hD⟩ := k.size
  refine ⟨h.meas.add k.meas,⟨C+D,fun p => (abs_add_le _ _).trans (add_le_add (hC p) (hD p))⟩,?_⟩
  apply lt_of_le_of_lt (measure_mono (t := Function.support f ∪ Function.support g) ?_)
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h.finite,k.finite⟩))
  exact fun p hp => by
    by_contra hh
    simp only [mem_union,mem_support,not_or,not_not] at hh
    exact hp (by simp [hh.1,hh.2])

lemma Probe.law (h : Probe a f) (hA : MeasurableSet A)
    (ha : Fixed (intensity a) (Function.support f) A) :
    (∫ ω in A, exp (-raw N f ω) ∂base a) =
      (base a).real A * exp (∫ x, exp (-f x)-1 ∂intensity a) := by
  let B := Function.support f
  let g := fun x => exp (-f x)
  let Y := fun ω => ENNReal.ofReal (exp (-raw N f ω))
  have hB : MeasurableSet B := h.meas (measurableSet_singleton _).compl
  have hf := h.finite
  have hj : Measurable (raw N f) := mraw h.meas
  have hm : Measurable g := h.meas.neg.exp
  have hy : Measurable Y := hj.neg.exp.ennreal_ofReal
  have hi : IntegrableOn g B (intensity a) := by
    obtain ⟨C,hC⟩ := h.size
    exact IntegrableOn.of_bound hf hm.aestronglyMeasurable (exp C)
      (ae_of_all _ fun x => by
        rw [norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((neg_le_abs _).trans (hC x)))
  have hg : ∀ᵐ ω ∂base a, ∀ x ∈ B,
      Y (mark a ω x) = ENNReal.ofReal (g x)*Y ω := by
    filter_upwards [(raw_int (intensity a) h.meas h.integrable).1] with ω hw
    intro x hx
    rw [show Y (mark a ω x) = ENNReal.ofReal (exp (-(∫ p, f p ∂N (Cloud.add (intensity a) ω x)))) by rfl,
      add_N,integral_add_measure hw (integrable_dirac (by finiteness)),integral_dirac,neg_add,exp_add,
      ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
    rfl
  have he := on_event (intensity a) hB hf hA ha hy hm.ennreal_ofReal
    (show 0 ≤ ∫ x in B, g x ∂intensity a from integral_nonneg fun _ => (exp_pos _).le)
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm hg (by
      intro ω hz
      simp only [Y,raw,empty (g := f) hz,neg_zero,exp_zero,ENNReal.ofReal_one])
  have hc : IntegrableOn (fun _ => (1:ℝ)) B (intensity a) :=
    integrableOn_const hf.ne
  have hu : (∫ x, exp (-f x)-1 ∂intensity a) = (∫ x in B, g x ∂intensity a)-(intensity a).real B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (by
      intro x hx; simp [show f x = 0 from notMem_support.mp hx]),
      integral_sub hi hc,setIntegral_const,smul_eq_mul,mul_one]
  rw [hu,integral_eq_lintegral_of_nonneg_ae (f := fun ω => exp (-raw N f ω)) (ae_of_all _ fun _ => (exp_pos _).le)
    hj.neg.exp.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal he).trans (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le]; rfl)

end StableHeat.Cloud
