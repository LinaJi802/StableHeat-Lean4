import StableHeat.Jet.Iterate

/-! Inversion and square roots on an interval bounded away from zero.
Both operations are obtained as limits of polynomials. -/
noncomputable section
namespace StableHeat.Jet
open Real Set
variable {ι : Type*} {F : Test ι} {δ : ℝ}

def inverse (F : Test ι) : Test ι :=
  ⟨fun x => (F.val x)⁻¹,fun x j => -(F.dir x j / (F.val x)^2)⟩
def radical (F : Test ι) : Test ι :=
  ⟨fun x => √(F.val x),fun x j => F.dir x j / (2*√(F.val x))⟩

lemma inverse_attractor (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → F.val x ∈ Icc δ 1) :
    Attractor (Test.const 1) (Test.const 1 - F) 0 δ⁻¹ (1-δ) (inverse F) := by
  have hu := (h 0 le_rfl).1.trans (h 0 le_rfl).2
  refine ⟨fun _ _ => zero_le_one,fun x hx => by rw [Test.sub_val]; exact sub_nonneg.mpr (h _ hx).2,le_rfl,
    (inv_pos.mpr hδ).le,⟨sub_nonneg.mpr hu,by linarith⟩,fun x hx => ?_,fun x hx => ?_,
    fun x hx => ?_,fun x hx j => ?_⟩
  · exact ⟨(inv_pos.mpr (hδ.trans_le (h _ hx).1)).le,by simpa only [one_div] using! one_div_le_one_div_of_le hδ (h _ hx).1⟩
  · simp only [Test.sub_val,Test.const_val,zero_mul,mul_zero,add_zero]
    linarith [(h _ hx).1]
  · have hp := hδ.trans_le (h _ hx).1
    simp only [step_val,Test.const_val,Test.sub_val,inverse]
    field_simp; ring
  · have hp := hδ.trans_le (h _ hx).1
    simp only [step_dir,Test.const_val,Test.sub_val,Test.const_dir,Test.sub_dir,inverse]
    field_simp; ring

lemma radical_attractor (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → F.val x ∈ Icc δ 1) :
    Attractor ((1/2:ℝ) • (Test.const 1 - F)) (Test.const 0) (1/2)
      (1-√δ) (1-√δ) (Test.const 1 - radical F) := by
  have he (r : ℝ) (hr : r ≤ 1) : √r ≤ 1 :=
    (Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one
  have hu := he _ ((h 0 le_rfl).1.trans (h 0 le_rfl).2)
  refine ⟨fun x hx => by rw [Test.smul_val,Test.sub_val]; exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h _ hx).2),
    fun _ _ => le_rfl,by norm_num,sub_nonneg.mpr hu,⟨sub_nonneg.mpr hu,
      sub_lt_self _ (Real.sqrt_pos.mpr hδ)⟩,fun x hx => ?_,fun x hx => ?_,
      fun x hx => ?_,fun x hx j => ?_⟩
  · rw [Test.sub_val]
    exact ⟨sub_nonneg.mpr (he _ (h _ hx).2),sub_le_sub_left (sqrt_le_sqrt (h _ hx).1) _⟩
  · simp only [Test.const_val]; linarith
  · simp only [step_val,Test.smul_val,Test.const_val,Test.sub_val,radical]
    linarith only [Real.sq_sqrt (hδ.le.trans (h _ hx).1)]
  · have hp := Real.sqrt_pos.mpr (hδ.trans_le (h _ hx).1)
    simp only [step_dir,Test.const_val,Test.sub_val,Test.const_dir,Test.smul_dir,Test.sub_dir,radical]
    field_simp; ring

namespace Generated
variable [Fintype ι]

lemma inverse_unit (hF : Generated F) (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → F.val x ∈ Icc δ 1) :
    Generated (inverse F) :=
  (inverse_attractor hδ h).generated (.const _) ((const _).sub hF)

lemma radical_unit (hF : Generated F) (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → F.val x ∈ Icc δ 1) :
    Generated (radical F) := by
  have he := (radical_attractor hδ h).generated (((const _).sub hF).scale _) (.const _)
  rw [show radical F = Test.const 1 - (Test.const 1 - radical F) by ext <;> simp]
  exact (const _).sub he

lemma normalize (hF : Generated F) (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → δ ≤ F.val x) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ x, 0 ≤ x → (c • F).val x ∈ Icc ε 1 := by
  obtain ⟨B,hB⟩ := hF.bound
  have hp := hδ.trans_le ((h 0 le_rfl).trans ((le_abs_self _).trans (hB.val _ le_rfl)))
  refine ⟨B⁻¹,B⁻¹*δ,by positivity,by positivity,fun x hx =>
    ⟨mul_le_mul_of_nonneg_left (h _ hx) (by positivity),?_⟩⟩
  rw [Test.smul_val,← div_eq_inv_mul,div_le_one hp]
  exact (le_abs_self _).trans (hB.val _ hx)

theorem inv (hF : Generated F) (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → δ ≤ F.val x) :
    Generated (inverse F) := by
  obtain ⟨c,ε,hc,he,hm⟩ := hF.normalize hδ h
  refine (((hF.scale c).inverse_unit he hm).scale c).congr (fun x hx => ?_) (fun x hx j => ?_)
  · have hp := hδ.trans_le (h _ hx)
    simp only [Test.smul_val,inverse]; field_simp
  · have hp := hδ.trans_le (h _ hx)
    simp only [Test.smul_dir,Test.smul_val,inverse]; field_simp

theorem sqrt (hF : Generated F) (hδ : 0 < δ) (h : ∀ x, 0 ≤ x → δ ≤ F.val x) :
    Generated (radical F) := by
  obtain ⟨c,ε,hc,he,hm⟩ := hF.normalize hδ h
  have h₀ := Real.sqrt_pos.mpr hc
  refine (((hF.scale c).radical_unit he hm).scale (√c)⁻¹).congr (fun x hx => ?_) (fun x hx j => ?_)
  · simp only [Test.smul_val,radical,Real.sqrt_mul hc.le]
    field_simp
  · have hp := Real.sqrt_pos.mpr (hδ.trans_le (h _ hx))
    simp only [Test.smul_dir,Test.smul_val,radical,Real.sqrt_mul hc.le]
    field_simp
    nlinarith only [congrArg (fun v => v * F.dir x j) (Real.sq_sqrt hc.le)]

end Generated
end StableHeat.Jet
