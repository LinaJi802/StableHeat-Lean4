import StableHeat.Approx.Closure

/-! Elementary integrable fields are represented by the difference of two ordinary integrals. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {𝓖 : Filtration ℝ m'}
   {proj : Ω' → Ω} {X V : Ω → ℝ}

lemma Plan.pull (h : Plan a ℱ t s F)
    (hproj : ∀ r, Measurable[𝓖 r,ℱ r] proj) : Plan a 𝓖 t s (F ∘ proj) := by
  induction h with
  | zero => exact .zero _
  | @branch s F G B _ hB _ _ ih ik =>
    classical
    convert branch _ (hproj _ hB) ih ik using 1
    ext ω p
    by_cases he : proj ω ∈ B <;> simp [he]
  | cons hs hr ht hf _ ih => exact .cons hs hr ht hf ih

lemma Plan.realize_sign (h : Plan a ℱ t s F) (N : Noise a P ℱ)
    (hp : b → ∀ ω p, 0 ≤ F ω p) : ∃ X V, Elementary N b t s F X V := by
  by_cases hb : b
  · have he : (fun ω p => max (F ω p) 0) = F := by ext; simp [hp hb]
    have hh := h.realize_comp (b := b) N (g := fun x => max x 0)
      (by fun_prop) (by simp) (fun _ _ => le_max_right _ _)
    rwa [he] at hh
  · exact h.realize_comp (b := b) N (g := id) continuous_id rfl (fun e => (hb e).elim)

lemma Elementary.ordinary (h : Elementary N b t s F X V) :
    ∀ᵐ ω ∂P, Integrable (F ω) (N.N ω) ∧ Integrable (F ω) (intensity a) ∧
      X ω = (∫ p, F ω p ∂N.N ω) - ∫ p, F ω p ∂intensity a := by
  induction h with
  | zero => simp
  | @branch s F G X Y V W B _ hB _ _ ih ik =>
    filter_upwards [ih,ik] with ω he hj
    by_cases h : ω ∈ B
    · simpa [h] using he
    · simpa [h] using hj
  | @cons s r F X V hs hr ht f hf _ _ ih =>
    filter_upwards [ih,N.finite hs hr hf] with ω hw he
    exact ⟨he.add hw.1,hf.integrable.add hw.2.1,by
      rw [integral_add he hw.1,integral_add hf.integrable hw.2.1,hw.2.2]
      unfold Noise.step compensated raw
      ring⟩

lemma toll_int {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} (h : Integrable f μ) : Integrable (fun x => toll (f x)) μ := by
  exact h.abs.mono' (toll_cont.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (toll_nn _)]; exact toll_le _)

end StableHeat.Poisson
