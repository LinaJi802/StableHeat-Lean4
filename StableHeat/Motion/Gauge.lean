import StableHeat.Motion.Scalar

/-! Integrated bounds for changes of killing rate. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


structure Cost (s T : ℝ) (V W : SpaceTime) (D : ℝ) : Prop where
  witness : ∃ f g : ℝ → ℝ, Amplitude f g ∧ f T - f s ≤ D ∧
    ∀ r ∈ Icc s T, ∀ y, W r y - V r y ≤ g r

namespace Cost

lemma of_le (h : ∀ r ∈ Icc s T, ∀ y, W r y ≤ V r y) : Cost s T V W 0 :=
  ⟨fun _ => 0,fun _ => 0,⟨fun _ _ => hasDerivAt_const _ _,fun _ _ => continuousAt_const⟩,
    by simp,fun _ hr y => sub_nonpos.mpr (h _ hr y)⟩

lemma refl (s T V) : Cost s T V V 0 := of_le fun _ _ _ => le_rfl

lemma mono (h : Cost s T V W C) (h' : C ≤ D) : Cost s T V W D := by
  obtain ⟨f,g,hf,hb,he⟩ := h.witness
  exact ⟨f,g,hf,hb.trans h',he⟩

lemma chain {U : SpaceTime} (h : Cost s T V W C) (k : Cost s T W U D) :
    Cost s T V U (C+D) := by
  obtain ⟨f,g,hf,hb,he⟩ := h.witness
  obtain ⟨f',g',hf',hb',he'⟩ := k.witness
  refine ⟨fun r => f r+f' r,fun r => g r+g' r,
    ⟨fun r hr => (hf.diff _ hr).add (hf'.diff _ hr),
      fun r hr => (hf.cont _ hr).add (hf'.cont _ hr)⟩,by linarith,?_⟩
  intro r hr y
  linarith only [he r hr y,he' r hr y]

lemma flat (h : ∀ r ∈ Icc s T, ∀ y, W r y - V r y ≤ C) : Cost s T V W (C*(T-s)) :=
  ⟨fun r => C*r,fun _ => C,⟨fun r _ => by simpa using (hasDerivAt_id' r).const_mul C,
    fun _ _ => continuousAt_const⟩,le_of_eq (mul_sub _ _ _).symm,h⟩

lemma power (h : ∀ r ∈ Icc s T, ∀ y, W r y - V r y ≤ C*d*r^(-d-1))
    (hc : 0 ≤ C) (ht : 0 < T) : Cost s T V W (C*s^(-d)) := by
  refine ⟨fun r => -C*r^(-d),fun r => C*d*r^(-d-1),⟨?_,?_⟩,?_,h⟩
  · intro r hr
    apply (((hasDerivAt_id' r).rpow_const (p := -d) (.inl hr.ne')).const_mul (-C)).congr_deriv
    ring
  · intro r hr
    exact continuousAt_const.mul ((continuousAt_id' r).rpow_const (.inl hr.ne'))
  · linarith only [mul_nonneg hc (rpow_nonneg ht.le (-d))]

lemma factor (h : Cost s T V W D) :
    ∃ f g : ℝ → ℝ, Amplitude f g ∧ f s = 1 ∧ f T ≤ exp D ∧ (∀ r, 0 < f r) ∧
      ∀ r ∈ Icc s T, ∀ y, (W r y - V r y)*f r ≤ g r := by
  obtain ⟨f,g,hf,hb,he⟩ := h.witness
  exact ⟨fun r => exp (f r - f s),fun r => exp (f r - f s)*g r,
    ⟨fun r hr => ((hf.diff _ hr).sub_const _).exp,fun r hr =>
      (Real.continuous_exp.continuousAt.comp (f := fun x => f x - f s)
        ((hf.cont_b hr).sub continuousAt_const)).mul (hf.cont _ hr)⟩,
    by simp,exp_le_exp.mpr hb,fun _ => exp_pos _,fun r hr y => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (he _ hr _) (exp_pos _).le⟩

end Cost

structure Sub (s T : ℝ) (W u : SpaceTime) : Prop where
  src : ∃ F, Segment s T u F ∧ ∀ r ∈ Icc s T, ∀ y, F r y ≤ -(W r y*u r y)

lemma Killed.lower (h : Killed s T W u) : Sub s T W u :=
  ⟨_,h.seg,fun _ _ _ => le_rfl⟩

namespace Sub

lemma restrict (h : Sub s T W u) (hs : s ≤ b) (ht : t ≤ T) : Sub b t W u := by
  obtain ⟨F,hf,he⟩ := h.src
  exact ⟨_,hf.restrict hs ht,fun _ hr => he _ (Icc_subset_Icc hs ht hr)⟩

lemma below (h : Sub s T W u) (k : Segment s T v G) (hst : s ≤ T)
    (hw : RateOn s T W) (h₀ : ∀ y, u s y ≤ v s y)
    (h₂ : ∀ r ∈ Icc s T, ∀ y, -(W r y * v r y) ≤ G r y) (x) : u T x ≤ v T x := by
  obtain ⟨F,hf,he⟩ := h.src
  exact hf.compare k hst hw h₀ he h₂ x

lemma remove (h : Sub s T V u) (k : Segment s T v G) (hs : 0 < s)
    (hv : ∀ r ∈ Icc s T, ∀ y, 0 ≤ v r y)
    (he : ∀ r ∈ Icc s T, ∀ y, -(W r y*v r y) ≤ G r y)
    (hc : Cost s T V W D) :
    ∃ f : ℝ → ℝ, f s = 1 ∧ f T ≤ exp D ∧
      Sub s T V (fun r y => u r y - f r * v r y) := by
  obtain ⟨F,hf,hu⟩ := h.src
  obtain ⟨f,g,hfg,h₁,h₂,h₃,h₄⟩ := hc.factor
  refine ⟨f,h₁,h₂,_,hf.sub (k.multiply hs hfg),?_⟩
  intro r hr y
  linarith only [hu r hr y,mul_le_mul_of_nonneg_right (h₄ _ hr y) (hv _ hr y),
    mul_le_mul_of_nonneg_left (he _ hr y) (h₃ r).le]

lemma compare (h : Sub s T V u) (k : Segment s T v G) (hs : 0 < s) (hst : s ≤ T)
    (hw : RateOn s T V) (hv : ∀ r ∈ Icc s T, ∀ y, 0 ≤ v r y)
    (h₀ : ∀ y, u s y ≤ v s y)
    (he : ∀ r ∈ Icc s T, ∀ y, -(W r y*v r y) ≤ G r y)
    (hc : Cost s T V W D) (x) : u T x ≤ exp D * v T x := by
  obtain ⟨f,hf,hb,hk⟩ := h.remove k hs hv he hc
  obtain ⟨F,hF,h₁⟩ := hk.src
  have h₂ := hF.negative hst hw (fun y => by simpa [hf] using h₀ y) h₁ x
  exact (sub_nonpos.mp h₂).trans (mul_le_mul_of_nonneg_right hb (hv _ (right_mem_Icc.mpr hst) _))

end Sub

lemma Killed.compare (h : Killed s T V u) (k : Killed s T W v) (hs : 0 < s) (hst : s ≤ T)
    (hw : RateOn s T V) (hv : ∀ r ∈ Icc s T, ∀ y, 0 ≤ v r y)
    (h₀ : ∀ y, u s y ≤ v s y) (hc : Cost s T V W D) (x) : u T x ≤ exp D * v T x :=
  h.lower.compare k.seg hs hst hw hv h₀ (fun _ _ _ => le_rfl) hc x

end StableHeat.Mix
