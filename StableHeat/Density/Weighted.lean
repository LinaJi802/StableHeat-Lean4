import StableHeat.Density.Difference

/-! Laplace differences yield mixed first moments with no differentiation
under a stochastic integral. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Topology Filter Heat Poisson
variable {a t B ε : ℝ} {μ : State} {f g : ℝ → ℝ}

lemma transform_add (hf : Data f) (hg : Data g) (μ : State) :
    transform (fun y => f y + g y) μ = transform f μ * transform g μ := by
  simp only [transform,eval_add _ hf.toBB hg.toBB,neg_add,exp_add]

lemma transform_nn (f : ℝ → ℝ) (μ : State) : 0 ≤ transform f μ := (exp_pos _).le
lemma transform_le (hf : Data f) (μ : State) : transform f μ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn μ hf.nn))

lemma transform_derivative (hf : Data f) (hg : Data g) (μ : State) :
    Tendsto (fun n => (transform f μ - transform (fun x => f x + mesh n*g x) μ) / mesh n)
      atTop (𝓝 (transform f μ * eval μ g)) := by
  obtain ⟨D,hD⟩ := hg.bound
  have hb (n x) : |mesh n*g x| ≤ mesh n*D := by
    rw [abs_mul,abs_of_pos (mesh_pos n)]
    exact mul_le_mul_of_nonneg_left (hD x) (mesh_pos n).le
  have he (x) : Tendsto (fun n => mesh n*g x / mesh n) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' (.of_forall fun n =>
      (mul_div_cancel_left₀ (g x) (mesh_pos n).ne').symm)
  have hh := first_limit μ mesh_pos (tendsto_nhdsWithin_iff.mp mesh_limit).1
    (fun n => hg.scale (mesh_pos n).le) hb he
  refine (hh.const_mul (transform f μ)).congr' (.of_forall fun n => ?_)
  simp only [transform_add hf (hg.scale (mesh_pos n).le)]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma Solution.laplace_gap (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (hle : ∀ x, f x ≤ g x) (ht : 0 ≤ t)
    (hb : ∀ x, delta a f g t x ≤ B) :
    (∫ ω, transform f (X t ω) - transform g (X t ω) ∂P) ≤ B*mass μ := by
  rw [integral_sub (h.transform_integrable ht hf.meas hf.nn)
    (h.transform_integrable ht hg.meas hg.nn),h.laplace ha hf ht,h.laplace ha hg ht]
  exact transform_gap μ (hf.sol ha t) (hg.sol ha t) (hf.ordered hg ha hle t) hb

theorem Solution.weighted (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (ht : 0 ≤ t)
    (hb : ∀ ε > 0, ∀ x, delta a f (fun z => f z + ε*g z) t x ≤ ε*B) :
    Integrable (fun ω => transform f (X t ω) * eval (X t ω) g) P ∧
    (∫ ω, transform f (X t ω) * eval (X t ω) g ∂P) ≤ B * mass μ := by
  let w := fun n x => f x + mesh n*g x
  have hw (n) : Data (w n) := hf.add (hg.scale (mesh_pos n).le)
  have hm (n z) : f z ≤ w n z := le_add_of_nonneg_right (mul_nonneg (mesh_pos n).le (hg.nn z))
  refine fatou_bound
    (Y := fun n ω => (transform f (X t ω) - transform (w n) (X t ω)) / mesh n)
    (fun n => ((h.transform_integrable ht hf.meas hf.nn).sub
      (h.transform_integrable ht (hw n).meas (hw n).nn)).div_const _) ?_
    (ae_of_all _ fun _ => transform_derivative hf hg _) ?_
  · intro n
    refine ae_of_all _ fun ω => div_nonneg (sub_nonneg.mpr ?_) (mesh_pos n).le
    exact exp_le_exp.mpr (neg_le_neg (integral_mono hf.integrable (hw n).integrable (hm n)))
  · intro n
    rw [integral_div,div_le_iff₀ (mesh_pos n)]
    exact (h.laplace_gap ha hf (hw n) (hm n) ht (hb _ (mesh_pos n))).trans_eq (by ring)

end StableHeat.SPDE
