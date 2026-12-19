import StableHeat.Cloud.Mecke

/-! Resampling a single bin leaves the infinite product law unchanged. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] (p : ℕ → Measure S) [∀ i, IsProbabilityMeasure (p i)]

lemma mupdate {A : Type*} [MeasurableSpace A] {x : A → ℕ → S} {v : A → S}
    (hx : Measurable x) (i : ℕ) (hv : Measurable v) :
    Measurable (fun a => update (x a) i (v a)) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j; simpa using hv
  · simp only [update_of_ne hj]
    exact (measurable_pi_apply j).comp hx

lemma iid_replace (i : ℕ) :
    ((Measure.infinitePi p).prod (Measure.infinitePi p)).map
      (fun q => update q.1 i (q.2 i)) = Measure.infinitePi p := by
  let F := fun (j : ℕ) (x : S × S) => if j = i then x.2 else x.1
  have hf (j) : Measurable (F j) := by unfold F; split <;> fun_prop
  have hu (j) : ((p j).prod (p j)).map (F j) = p j := by
    unfold F
    by_cases h : j = i <;> simp [h]
  have he := Measure.infinitePi_map_pi (fun j => (p j).prod (p j)) hf
  simp_rw [hu] at he
  rw [← Measure.infinitePi_prod_infinitePi p,Measure.map_map (by fun_prop) (by fun_prop)] at he
  convert he using 2
  ext q j
  by_cases h : j = i
  · subst j; simp [F]
  · simp [F,h]

theorem replace_lintegral (i : ℕ) {f : (ℕ → S) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.infinitePi p) =
      ∫⁻ x, ∫⁻ b, f (update x i b) ∂p i ∂Measure.infinitePi p := by
  have hm : Measurable (fun q : (ℕ → S) × (ℕ → S) => update q.1 i (q.2 i)) :=
    mupdate measurable_fst _ ((measurable_pi_apply _).comp measurable_snd)
  conv_lhs => rw [← iid_replace p i,lintegral_map hf hm]
  refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (lintegral_congr fun x => ?_)
  have he := lintegral_map (μ := Measure.infinitePi p) (f := fun v => f (update x i v))
    (hf.comp (mupdate measurable_const i measurable_id')) (measurable_pi_apply i)
  rw [Measure.infinitePi_map_eval] at he
  exact he.symm

end StableHeat.Cloud
