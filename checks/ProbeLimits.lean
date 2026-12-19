import checks.DenseProbes

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}
variable {k : ℕ} {n : ℕ → ℕ} {L : ℝ}

omit m in
lemma output_probe_limit {w : Ω}
    (hw : IsCadlag (fun t => X (max t 0) w)) (t : ℝ)
    (h : ∀ y, Tendsto (fun i => probe k (n i) y) atTop (𝓝 (f y)))
    (hl : ∀ y, Tendsto (fun i => lap (probe k (n i)) y) atTop (𝓝 (lap f y))) :
    Tendsto (fun i => output X (probe k (n i)) 0 t w) atTop (𝓝 (output X f 0 t w)) := by
  let F i := probe k (n i)
  have hu (μ : State) : Tendsto (fun i => eval μ (F i)) atTop (𝓝 (eval μ f)) :=
    eval_limit μ (fun i => (probe_test k (n i)).meas) (fun i => (probe_bound _ _).1) h
  have hv (μ : State) : Tendsto (fun i => eval μ (lap (F i))) atTop (𝓝 (eval μ (lap f))) :=
    eval_limit μ (fun i => (probe_test k (n i)).lap_continuous.measurable)
      (fun i => (probe_bound _ _).2) hl
  refine ((hu _).sub (hu _)).sub (Tendsto.const_mul (1/2:ℝ) ?_)
  refine tendsto_integral_of_dominated_convergence (fun r => (k:ℝ)*mass (X r w))
    (fun i => (along (probe_test k (n i)).eval_lap_cont hw le_rfl t).aestronglyMeasurable)
    ((along_mass hw le_rfl t).const_mul _) ?_ (ae_of_all _ fun r => hv (X r w))
  exact fun i => ae_of_all _ fun r => by
    rw [Real.norm_eq_abs]
    exact bound_eval _ (probe_bound _ _).2

omit m in
lemma source_limit {fₙ : ℕ → ℝ → ℝ} (h : ∀ y, Tendsto (fun i => fₙ i y) atTop (𝓝 (f y)))
    (u : Density Ω) (a s t w p) :
    Tendsto (fun i => source a u (fₙ i) s t w p) atTop (𝓝 (source a u f s t w p)) := by
  by_cases hp : p.1 ∈ Ioc s t
  · simp only [source,shape,ite_eq_left hp]
    exact ((h _).mul_const _).mul_const _
  simp only [source,shape,ite_eq_right hp]
  exact tendsto_const_nhds

omit m in
lemma source_le (u : Density Ω) (a s t w p) (hf : ∀ x, |f x| ≤ L) :
    toll (source a u f s t w p) ≤ toll (source a u (fun _ => L) s t w p) := by
  apply κ_mono (abs_nonneg _)
  simp only [source,shape]
  split
  · simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hf _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
  exact le_rfl

lemma finite_constant (H : ProcessOn P ℱ μ X u T) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : t ≤ T) (L : ℝ) :
    ∀ᵐ w ∂P, Integrable (fun p => toll (source a u (fun _ => L) 0 t w p)) (intensity a) := by
  filter_upwards [H.panel_mass] with w hw
  exact (shape_bound ha le_rfl (measurable_const (a := L)) (fun _ => le_refl |L|)
    (H.predictable.section w) (fun _ => H.nonneg _ _ _) (hw t ht).int).int

end StableHeat.Restart

#print axioms StableHeat.Restart.output_probe_limit
#print axioms StableHeat.Restart.source_limit
#print axioms StableHeat.Restart.source_le
#print axioms StableHeat.Restart.finite_constant

