import checks.SquarePrimitive

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

lemma built_continuous [SFinite Q] (hT : 0 ≤ T) (hi : Integrable R (clock Q 0 T)) :
    ∀ᵐ w ∂Q, ContinuousOn (fun t => built R t w) (Icc 0 T) := by
  filter_upwards [hi.prod_right_ae] with w hw
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (show IntegrableOn (fun s => R (w,s)) (Ioc 0 T) volume from hw)
  have hc := (hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  rw [uIcc_of_le hT] at hc
  exact hc.congr (fun t ht => (intervalIntegral.integral_of_le ht.1).symm)

lemma trace_built [SFinite Q] (hT : 0 ≤ T)
    (hm : Measurable[pred ℱ] (fun q : ℝ × Ω => R (q.2,q.1)))
    (hi : Integrable R (clock Q 0 T))
    (hb : ∃ C : ℝ, ∀ᵐ w ∂Q, (∫ s in Ioc (0:ℝ) T, |R (w,s)|) ≤ C) :
    Trace Q ℱ T (built R) (built R) := by
  have h := earlier_built hm
  refine ⟨?_,fun s _ => h.read s,h,?_,?_⟩
  · obtain ⟨C,hC⟩ := hb
    refine ⟨C,?_⟩
    filter_upwards [hi.prod_right_ae,hC] with w hw hC t ht
    rw [built,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    simp only [Real.norm_eq_abs]
    exact (setIntegral_mono_set (f := fun s => |R (w,s)|) hw.abs
      (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall
        (fun _ hx => Ioc_subset_Ioc le_rfl ht.2 hx))).trans hC
  · filter_upwards [built_continuous hT hi] with w hw s hs
    exact (hw _ hs).tendsto.mono_left (nhdsWithin_mono _ (Icc_subset_Icc_left hs.1))
  filter_upwards [built_continuous hT hi] with w hw s hs
  exact (hw _ (Ioc_subset_Icc_self hs)).tendsto.mono_left (past_filter hs)

omit m in
lemma pace_zero_jump (ρ : Ω × Mark → ℝ≥0∞) (X₀ : Track Ω) (D : Fee Ω) (a : ℝ) :
    pace a (secondBill ρ X₀ D 0) =
      fun q => 2 * X₀ q.2 q.1 * pace a D q := by
  funext q
  simp only [pace,secondBill,panel,bracket,impulse,pastValue,Pi.zero_apply,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  simp_rw [← mul_assoc]
  exact integral_const_mul _ _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.built_continuous
#print axioms StableHeat.Growth.Sampling.Quadratic.trace_built
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_zero_jump

