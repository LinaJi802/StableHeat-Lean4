import StableHeat.SPDE.Stopping

/-!
# A weak backward equation is enough

Convergence of the Laplacian and the time derivative separately is not
needed. Only their sum has to converge to the nonlinear absorption.
-/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Real Filter Topology Poisson
variable {T s t v a B : ℝ} {f g : Surface} {q : ℝ → State}

structure Backward (a T : ℝ) (f : Surface) where
  nonneg : ∀ r ∈ Icc 0 T, ∀ x, 0 ≤ f r x
  base : Regular T f
  F : ℕ → Surface
  D : ℕ → Surface
  G : ℕ → Surface
  curve : ∀ k, Curve T (F k) (D k)
  regular : ∀ k, Regular T (G k)
  equation : ∀ k, ∀ r ∈ Icc 0 T, ∀ y, G k r y = D k r y + 1/2*Lap (F k) r y
  bound : ∃ B ≥ 0, ∀ k, ∀ r ∈ Icc 0 T, ∀ x, |F k r x| ≤ B ∧ |G k r x| ≤ B
  limits : ∀ r ∈ Icc 0 T, ∀ y,
    Tendsto (fun k => F k r y) atTop (𝓝 (f r y)) ∧
    Tendsto (fun k => G k r y) atTop (𝓝 (f r y ^ a))

lemma movingQ_limit {G : ℕ → Surface}
    (hc : Cad q) (hs : 0 ≤ s) (ht : t ≤ T) (hv : 0 ≤ v)
    (hg : ∀ k, Regular T (G k)) (hb : ∀ k, ∀ r ∈ Icc 0 T, ∀ y, |G k r y| ≤ B)
    (he : ∀ r ∈ Icc 0 T, ∀ y, Tendsto (fun k => G k r y) atTop (𝓝 (g r y))) :
    Tendsto (fun k => movingQ q v (G k) s t) atTop (𝓝 (movingQ q v g s t)) := by
  have h₀ := le_min hs hv
  have ht' := (min_le_left t v).trans ht
  refine tendsto_integral_of_dominated_convergence (fun r => B*mass (q r))
    (fun k => ((hg k).along hc h₀ ht').aestronglyMeasurable)
    ((hc.integrable mass_cont h₀ _).const_mul _) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact bound_eval _ (hb _ _ (Icc_subset_Icc h₀ ht' (Ioc_subset_Icc_self hr)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hh := Icc_subset_Icc h₀ ht' (Ioc_subset_Icc_self hr)
    exact eval_limit (q r) (fun k => ((hg k).space r hh).measurable) (fun k => hb k _ hh) (he _ hh)

lemma movingQ_bound (hg : Regular T g) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Icc 0 T, ∀ y, |g r y| ≤ B) (hc : Cad q)
    (hs : 0 ≤ s) (ht : t ≤ T) (hv : 0 ≤ v) :
    movingQ q v g s t ≤ B * ∫ r in Ioc 0 v, mass (q r) := by
  have hi := hc.integrable mass_cont le_rfl v
  have hm : Ioc (min s v) (min t v) ⊆ Ioc 0 v :=
    Ioc_subset_Ioc (le_min hs hv) (min_le_right _ _)
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (hi.const_mul B)
    (ae_of_all _ fun r => mul_nonneg hB (mass_nn (q r))) (ae_of_all _ fun _ hr => hm hr))
  have ht' := (min_le_left t v).trans ht
  refine setIntegral_mono_on (hg.along hc (le_min hs hv) ht')
    (IntegrableOn.mono_set (hi.const_mul B) hm) measurableSet_Ioc ?_
  intro r hr
  exact (le_abs_self _).trans
    (bound_eval _ (hb _ (Icc_subset_Icc (le_min hs hv) ht' (Ioc_subset_Icc_self hr))))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ}

theorem Segment.backward (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Backward a T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    UnitMean P (ℱ s) (fun ω => exp (-endpoint (path X ω) (τ n ω) f s t)) := by
  let _ := N.complete
  have ha' := (zero_lt_one.trans ha.1).le
  obtain ⟨C,hC,hc⟩ := hf.bound
  have hb (k r) (hr : r ∈ Icc (0:ℝ) T) (y) : |power a (hf.F k) r y| ≤ C^a := by
    have h₀ := (hf.curve k).nonneg _ hr y
    rw [power,abs_of_nonneg (rpow_nonneg h₀ _)]
    exact rpow_le_rpow h₀ ((le_abs_self _).trans (hc k _ hr y).1) ha'
  have e (k) := h.moving ha hl he n (hf.curve k) hs hst ht
  have e' : Exponential a P ℱ s t
      (fun ω => endpoint (path X ω) (τ n ω) f s t - movingQ (path X ω) (τ n ω) (power a f) s t)
      (fun ω => movingQ (path X ω) (τ n ω) (power a f) s t) := by
    refine Exponential.limit e (K := C^a*n) ?_ ?_ ?_
    · intro k
      filter_upwards [h.cadlag,hl.control n] with ω hw hw'
      exact (movingQ_bound (q := path X ω) ((hf.curve k).pow ha') (rpow_nonneg hC _)
        (hb k) hw hs ht (hl.bounds n ω).1).trans
        (mul_le_mul_of_nonneg_left hw' (rpow_nonneg hC _))
    · filter_upwards [h.cadlag] with ω hw
      have hv := (hl.bounds n ω).1
      have l (r) (hr : r ∈ Icc (0:ℝ) T) :=
        eval_limit (path X ω r) (fun k => ((hf.curve k).base.space r hr).measurable)
          (fun k y => (hc k _ hr y).1) (fun y => (hf.limits r hr y).1)
      have lim := (l _ ⟨le_min (hs.trans hst) hv,(min_le_left _ _).trans ht⟩).sub
        (l _ ⟨le_min hs hv,(min_le_left _ _).trans (hst.trans ht)⟩)
      have hv' := movingQ_limit (g := power a f) (q := path X ω) hw hs ht hv hf.regular
        (fun k _ hr y => (hc k _ hr y).2) (fun r hr y => (hf.limits r hr y).2)
      exact (lim.sub hv').congr' (.of_forall fun k =>
        ((hf.curve k).stop (q := path X ω) hw hv hs hst ht (hf.equation k)).symm)
    · filter_upwards [h.cadlag] with ω hw
      exact movingQ_limit (G := fun k => power a (hf.F k)) (q := path X ω) hw hs ht
        (hl.bounds n ω).1 (fun k => (hf.curve k).pow ha') hb
        (fun r hr y => (hf.limits r hr y).1.rpow_const (.inr ha'))
  convert e'.law 1 zero_lt_one using 1
  ext ω
  simp only [tilt,one_mul,one_rpow]
  congr 1
  ring

end StableHeat.SPDE
