import StableHeat.HalfLine.Solution

/-! Every solution on a real-indexed filtration restricts to the nonnegative time axis with the same driving measure. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

variable [IsProbabilityMeasure P] {R : Counting.Rain a P ℱ} {μ : State}
  {X : Path Ω} {u : Density Ω}

omit m in
lemma restrict_input (a : ℝ) (u : Density Ω) (f : ℝ → ℝ) (T : ℝ≥0) :
    input a (fun t => u t) f T =
      fun w p => if p.1 ∈ Ioc 0 (T:ℝ) then f p.2.1 * u p.1 w p.2.1 ^ (1/a) * p.2.2 else 0 := by
  funext w p
  unfold input
  split
  · rename_i ht
    simp only [Real.coe_toNNReal _ ht.1.le]
  rfl

omit m in
lemma restrict_test (X : Path Ω) (w : Ω) (f : ℝ → ℝ) (t : ℝ) :
    (∫ r in Ioc (0:ℝ) t, eval (X r.toNNReal w) f) =
    ∫ r in Ioc (0:ℝ) t, eval (X r w) f := by
  refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
  rw [Real.coe_toNNReal _ hr.1.le]

theorem restrict_solution (h : Counting.Solves R μ X u) :
    Solves (down R) μ (fun t => X t) (fun t => u t) := by
  refine ⟨fun t => h.adapted t t.coe_nonneg,?_,h.initial,fun _ => h.nonneg _,pred_down h.predictable,
    ?_,?_⟩
  · filter_upwards [h.cadlag] with w hw
    simpa using cadlag_down hw
  · have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h.represents,he] with p hp ht
    rw [Real.coe_toNNReal _ ht.le]
    exact hp
  intro f hf
  obtain ⟨I,⟨hc,hI⟩,he⟩ := h.equation f hf
  refine ⟨fun t => I t,?_,?_,?_⟩
  · filter_upwards [hc] with w hw
    simpa using cadlag_down hw
  · intro t
    rw [restrict_input,compensated_iff]
    exact integral_down (hI t t.coe_nonneg)
  filter_upwards [he] with w hw t
  rw [restrict_test]
  exact hw t t.coe_nonneg

end StableHeat.HalfLine

