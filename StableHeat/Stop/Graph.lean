import StableHeat.Stop.Cost

/-! Fatou comparison of a limiting process with any elementary stochastic integral. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function Joint
variable {X Y V : Ω → ℝ} {H : ℕ → Field Ω} {Z : ℕ → Ω → ℝ} {ε C : ℝ}


structure Graph (N : Noise a P ℱ) (b : Prop) (s t : ℝ) (F : Field Ω) (X : Ω → ℝ)
    (H : ℕ → Field Ω) (Z : ℕ → Ω → ℝ) (B : Ω × Mark → ℝ) : Prop where
  step : ∀ n, IsIntegral N b s t (H n) (Z n)
  meas : Measurable (uncurry F)
  approx : ∀ n, Measurable (uncurry (H n))
  int : Integrable B (P.prod (intensity a))
  dom : ∀ n, ∀ᵐ q ∂P.prod (intensity a), toll (H n q.1 q.2) ≤ B q
  field : ∀ᵐ q ∂P.prod (intensity a), Tendsto (fun n => H n q.1 q.2) atTop (𝓝 (F q.1 q.2))
  tends : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (X w))

variable {B : Ω × Mark → ℝ}

lemma Graph.cost (h : Graph N b s t F X H Z B) :
    Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a)) :=
  toll_domain h.meas h.int (toll_bound_limit (u := fun n => uncurry (H n)) h.dom h.field)

lemma Graph.reached (h : Graph N b s t F X H Z B) : Reached N b s t F := by
  intro ε he
  have hh := toll_convergence (f := uncurry F) h.approx h.int h.dom h.field h.meas h.cost
  simp only [sub_self,toll,abs_zero,κ_zero,integral_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds he)).exists
  exact (h.step n).reached h.meas h.cost hn

variable [IsProbabilityMeasure P]

lemma Elementary.integral (h : Elementary N b t s F X V) : IsIntegral N b s t F X := by
  refine ⟨⟨fun _ => F,fun _ => X,fun _ => V,fun _ => h,
    ae_of_all _ fun _ => tendsto_const_nhds,⟨_,toll_int (h.plan.int P),?_⟩,
    ae_of_all _ fun _ => tendsto_const_nhds,⟨_,h.centered.1.norm,?_⟩⟩⟩
  · exact fun _ => ae_of_all _ fun _ => le_rfl
  · exact fun _ => ae_of_all _ fun _ => le_rfl

lemma Graph.compare (h : Graph N b s t F X H Z B) (hg : Elementary N b t s G Y V)
    (hc : (∫ q, toll (G q.1 q.2-F q.1 q.2) ∂P.prod (intensity a)) < C) (he : 0 < ε) :
    Budget P (fun w => |X w-Y w|) (4*ε + 2*(1+ε⁻¹)*C) := by
  have hlim := toll_convergence (f := uncurry F) h.approx h.int h.dom h.field
    hg.plan.measurable (toll_int (hg.plan.int P))
  have hc' : (∫ q, toll (uncurry F q-uncurry G q) ∂P.prod (intensity a)) < C := by
    simp_rw [toll,abs_sub_comm (uncurry F _)]
    exact hc
  have hh (n) := ((h.step n).weaken (fun h : False => h.elim)).add hg.integral.neg
  refine fatou_eventual (u := fun n w => |Z n w-Y w|)
    (fun n => ((h.step n).centered.1.sub hg.centered.1).abs)
    (fun _ _ => abs_nonneg _) (h.tends.mono fun w hw => (hw.sub_const (Y w)).abs) ?_
  filter_upwards [hlim.eventually (ge_mem_nhds hc')] with n hn
  have hi := mod_int (h.approx n) hg.plan.measurable (toll_domain (h.approx n) h.int (h.dom n))
    (toll_int (hg.plan.int P))
  rw [integral_prod _ hi] at hn
  exact ((hh n).L1 he).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity)))

end StableHeat.Poisson

