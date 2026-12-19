import StableHeat.SPDE.Partition

/-! Cancellation of the time derivative beyond the stopping time. -/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Real Filter Topology Grid
variable {T s t v a : ℝ} {f d g : Surface} {q : ℝ → State}

lemma Regular.along (h : Regular T f) (hc : Cad q)
    (hs : 0 ≤ s) (ht : t ≤ T) : IntegrableOn (fun r => eval (q r) (f r)) (Ioc s t) := by
  obtain ⟨B,_,hb⟩ := h.bound
  by_cases hst : s ≤ t
  · apply ((hc.integrable mass_cont hs t).const_mul B).mono'
    · have he n : IntegrableOn (sample (spatial q f) n s t) (Ioc s t) := by
        simpa only [min_eq_left hst,min_self] using (h.spatial_good hc).integrable hs hst ht t n
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (he n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ((h.eval_cont (q r)).mono (Icc_subset_Icc hs ht)
        r (Ioc_subset_Icc_self hr)).tendsto.comp (converges hr).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs]
      exact bound_eval _ (hb r (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hr)))
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hst)]

lemma Regular.value_integrable (h : Regular T f) {r} (hr : r ∈ Icc 0 T) (μ : State) :
    Integrable (f r) (μ : Measure ℝ) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact Integrable.of_bound (h.space _ hr).aestronglyMeasurable B
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb r hr y)

lemma Regular.sum (h : Regular T f) (k : Regular T d) (c : ℝ) :
    Regular T (fun r y => f r y + c*d r y) := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := k.bound
  refine ⟨fun _ hr => (h.space _ hr).add (continuous_const.mul (k.space _ hr)),
    fun y => (h.time y).add (continuousOn_const.mul (k.time y)),A+|c| * B,by positivity,
    fun r hr y => (abs_add_le _ _).trans (add_le_add (ha _ hr y) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ hr y) (abs_nonneg c)

lemma Curve.stop_time (h : Curve T f d) (hc : Cad q) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    change q v f s t - (∫ r in Ioc s t, eval (q (min r v)) (d r)) =
    eval (q (min t v)) (f (min t v)) - eval (q (min s v)) (f (min s v)) -
      ∫ r in Ioc (min s v) (min t v), eval (q r) (d r) := by
  have left (b) (hb : b ≤ v) :
      EqOn (fun r => eval (q (min r v)) (d r)) (fun r => eval (q r) (d r)) (Ioc s b) :=
    fun r hr => by simp only [min_eq_left (hr.2.trans hb)]
  have right (b) (hb : v ≤ b) :
      EqOn (fun r => eval (q (min r v)) (d r)) (fun r => eval (q v) (d r)) (Ioc b t) :=
    fun r hr => by simp only [min_eq_right (hb.trans hr.1.le)]
  unfold change
  rcases le_total t v with htv|htv
  · rw [min_eq_left htv,min_eq_left (hst.trans htv),setIntegral_congr_fun measurableSet_Ioc
      (left t htv)]
  rw [min_eq_right htv]
  rcases le_total v s with hvs|hvs
  · rw [min_eq_right hvs,setIntegral_congr_fun measurableSet_Ioc (right s hvs),
      ← h.evolve s hs t ⟨hst,ht⟩]
    simp
  have h₁ := (h.time.along hc hs (htv.trans ht)).congr_fun (left v le_rfl).symm measurableSet_Ioc
  have h₂ := (((h.time.eval_cont (q v)).mono
    (Icc_subset_Icc hv ht)).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have h₃ := h₂.congr_fun (right v le_rfl).symm measurableSet_Ioc
  rw [min_eq_left hvs,← Ioc_union_Ioc_eq_Ioc hvs htv,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₃,
    setIntegral_congr_fun measurableSet_Ioc (left v le_rfl),
    setIntegral_congr_fun measurableSet_Ioc (right v le_rfl),← h.evolve v hv t ⟨htv,ht⟩]
  ring

def endpoint (q : ℝ → State) (v : ℝ) (f : Surface) (s t : ℝ) :=
  eval (q (min t v)) (f (min t v)) - eval (q (min s v)) (f (min s v))

theorem Curve.stop (h : Curve T f d) (hc : Cad q) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (he : ∀ r ∈ Icc 0 T, ∀ y, g r y = d r y + 1/2*Lap f r y) :
    movingI q v f d s t = endpoint q v f s t - movingQ q v g s t := by
  have h₀ := le_min hs hv
  have ht' := (min_le_left t v).trans ht
  have e : movingQ q v g s t = (∫ r in Ioc (min s v) (min t v), eval (q r) (d r)) +
      1/2 * ∫ r in Ioc (min s v) (min t v), eval (q r) (Lap f r) := by
    rw [movingQ,← integral_const_mul,← integral_add (h.time.along hc h₀ ht')
      ((h.space.along hc h₀ ht').const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr' := Icc_subset_Icc h₀ ht' (Ioc_subset_Icc_self hr)
    dsimp only
    rw [show g r = _ from funext (he _ hr'),eval,
      integral_add (h.time.value_integrable hr' _) ((h.space.value_integrable hr' _).const_mul _),
      integral_const_mul]
    rfl
  rw [movingI,h.stop_time hc hv hs hst ht,e,endpoint]
  ring

end StableHeat.SPDE
