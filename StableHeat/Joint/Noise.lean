import StableHeat.Joint.Space

/-! Conditional Laplace functional in the enlarged, right-continuous joint filtration. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
variable {a s t r : ℝ} {f : Mark → ℝ}


lemma raw_abs (hf : Slab a s t f) :
    Integrable (raw N (fun p => |f p|)) (base a) :=
  (raw_int _ (continuous_abs.measurable.comp hf.meas) hf.integrable.abs).2.1

lemma exp_abs (hf : Slab a s t f) :
    Integrable (fun ω => exp (raw N (fun p => |f p|) ω)) (base a) := by
  have h := hf.comp (g := fun x => -|x|) (by fun_prop) (by simp)
  have hh := law_slab h MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
  simp only [Measure.restrict_univ,probReal_univ,one_mul,raw,integral_neg,neg_neg] at hh
  by_contra hn
  exact (exp_pos _).ne' (hh.symm.trans (integral_undef hn))

open Poisson.Slab

lemma after_bound (r : ℝ) {m : Measure Mark} (h : Integrable f m) :
    |∫ p, after r f p ∂m| ≤ ∫ p, |f p| ∂m := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) h.abs (ae_of_all _ fun p => ?_))
  dsimp only [after]
  split <;> simp

lemma after_tendsto (hf : Slab a s t f) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s))
    {m : Measure Mark} (h : Integrable f m) :
    Tendsto (fun n => ∫ p, after (u n) f p ∂m) atTop (𝓝 (∫ p, f p ∂m)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hf.cut (u n)).2.meas.aestronglyMeasurable)
    h.abs (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · rw [norm_eq_abs]
    unfold after
    split <;> simp
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : s < p.1
    · filter_upwards [hu.eventually (gt_mem_nhds h)] with n hn
      exact (ite_eq_right (not_le.mpr hn)).symm
    exact Eventually.of_forall fun n => by simp [after,hf.time p (fun hh => h hh.1)]

lemma mean_event (hf : Slab a s t f)
    {B : Set Space} (hB : MeasurableSet[(stages a).rightCont s] B) :
    (∫ w in B, raw N f (proj a w) ∂dist a) = (dist a).real B * ∫ p, f p ∂intensity a := by
  obtain ⟨u,hu,h⟩ := down_times s
  have hi := raw_int (intensity a) hf.meas hf.integrable
  rw [← hi.2.2]
  refine factor_limit (G := fun n => raw N (after (u n) f))
    (fun n => mraw (hf.cut (u n)).2.meas) (raw_abs hf)
    (fun n => hi.1.mono fun _ hh => after_bound _ hh)
    (hi.1.mono fun _ hh => after_tendsto hf h hh) (fun n => ⟨_,hu n,?_⟩) hB
  exact factor fun _ hA => mean_slab (hf.cut (u n)).2 hA.1 (locked_past hA (hf.cut (u n)).2)

lemma law_event (hf : Slab a s t f)
    {B : Set Space} (hB : MeasurableSet[(stages a).rightCont s] B) :
    (∫ w in B, exp (-raw N f (proj a w)) ∂dist a) =
      (dist a).real B * exp (∫ p, exp (-f p)-1 ∂intensity a) := by
  obtain ⟨u,hu,h⟩ := down_times s
  have hi := raw_int (intensity a) hf.meas hf.integrable
  have he := law_slab hf MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
  rw [Measure.restrict_univ,probReal_univ,one_mul] at he
  rw [← he]
  refine factor_limit (g := fun ω => exp (-raw N f ω)) (G := fun n ω => exp (-raw N (after (u n) f) ω))
    (fun n => (mraw (hf.cut (u n)).2.meas).neg.exp) (exp_abs hf)
    (fun n => hi.1.mono fun _ hh => ?_)
    (hi.1.mono fun _ hh => (Real.continuous_exp.tendsto _).comp (after_tendsto hf h hh).neg) (fun n => ⟨_,hu n,?_⟩) hB
  · rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact (neg_le_abs _).trans (after_bound _ hh)
  exact factor fun _ hA => law_slab (hf.cut (u n)).2 hA.1 (locked_past hA (hf.cut (u n)).2)

lemma finite (hf : Slab a s t f) : ∀ᵐ w ∂Q a, Integrable f (N (config a w)) := by
  have hu : ∀ᵐ ω ∂base a, Integrable f (N ω) := (raw_int (intensity a) hf.meas hf.integrable).1
  exact (preserves a).quasiMeasurePreserving.ae hu

def rain (a : ℝ) : Noise a (Q a) (F a) where
  N := N ∘ config a
  usual := inferInstance
  complete := inferInstance
  support := (preserves a).quasiMeasurePreserving.ae (Cloud.support a)
  adapted := fun _ _ hf => (raw_adapted hf).comp (config_adapted _ _)
  finite := fun _ _ hf => finite hf
  mean := by
    intro s t g _ _ hg B hB
    exact augment_eq (P := dist a) (ℱ := (stages a).rightCont) (s := s)
      (X := raw N g ∘ proj a) hB ((mraw hg.meas).comp (proj_spec a).meas) (fun _ => mean_event hg)
  law := by
    intro s t g _ _ hg B hB
    exact augment_eq (P := dist a) (ℱ := (stages a).rightCont) (s := s)
      (X := fun w => exp (-raw N g (proj a w))) hB
      (((mraw hg.meas).comp (proj_spec a).meas).neg.exp) (fun _ => law_event hg)

end StableHeat.Joint
