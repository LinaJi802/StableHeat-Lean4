import StableHeat.Poisson.Elementary

/-! A discrete exponential identity and a predictable truncation
that controls its second moment. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Real Filter
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F : Field Ω} {X V : Ω → ℝ} {positive : Prop}

namespace Elementary

theorem truncate (h : Elementary N positive t s F X V) {K : ℝ} (hK : 0 ≤ K) :
    ∃ F' X' V', Elementary N positive t s F' X' V' ∧
      (∀ ω, V' ω ≤ K) ∧ ∀ ω, V ω ≤ K → X' ω = X ω ∧ V' ω = V ω := by
  induction h generalizing K with
  | zero s => exact ⟨_,_,_,.zero s,fun _ => hK,fun _ _ => ⟨rfl,rfl⟩⟩
  | branch B hB _ _ ih ik =>
    obtain ⟨_,_,_,h,hv,he⟩ := ih hK
    obtain ⟨_,_,_,k,hw,hd⟩ := ik hK
    refine ⟨_,_,_,.branch B hB h k,fun ω => ?_,fun ω => ?_⟩
    · by_cases hω : ω ∈ B
      · rw [piecewise_eq_of_mem _ _ _ hω]; exact hv ω
      · rw [piecewise_eq_of_notMem _ _ _ hω]; exact hw ω
    · by_cases hω : ω ∈ B
      · simpa only [piecewise_eq_of_mem _ _ _ hω] using he ω
      · simpa only [piecewise_eq_of_notMem _ _ _ hω] using hd ω
  | @cons s r F X V hs hsr hrt f hf hn tail ih =>
    rcases le_or_gt (action (intensity a) f) K with h|h
    · obtain ⟨_,_,_,h',hv,he⟩ := ih (sub_nonneg.mpr h)
      refine ⟨_,_,_,.cons hs hsr hrt hf hn h',fun ω =>
        (le_sub_iff_add_le'.mp (hv ω)),fun ω hω => ?_⟩
      obtain ⟨h₁,h₂⟩ := he ω (le_sub_iff_add_le'.mpr hω)
      simp only [h₁,h₂,and_self]
    · refine ⟨_,_,_,.zero s,fun _ => hK,fun ω hω => ?_⟩
      exact False.elim (h.not_ge ((le_add_of_nonneg_right (tail.nn ω)).trans hω))

lemma scale {c : ℝ} (hc : 0 ≤ c) (h : Elementary N positive t s F X V) :
    ∃ W, Elementary N positive t s (fun ω p => c*F ω p) (fun ω => c*X ω) W := by
  induction h with
  | zero s => exact ⟨_,by simpa using (zero (N := N) (positive := positive) (t := t) s)⟩
  | @branch s F G X Y V W B _ hB _ _ ih ik =>
    obtain ⟨V',hi⟩ := ih
    obtain ⟨W',hk⟩ := ik
    refine ⟨B.piecewise V' W',?_⟩
    convert branch B hB hi hk using 1
    · ext ω p; by_cases hω : ω ∈ B <;> simp [hω]
    · ext ω; by_cases hω : ω ∈ B <;> simp [hω]
  | cons hs hsr hrt hf hn _ ih =>
    obtain ⟨W,hw⟩ := ih
    have hh := cons hs hsr hrt (hf.mul c) (fun h p => mul_nonneg hc (hn h p)) hw
    exact ⟨_,by simpa only [Noise.step_scale,mul_add] using hh⟩

def density (X V : Ω → ℝ) (ω : Ω) := exp (-X ω - V ω)

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma step_density {f : Mark → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : Slab a s t f)
    (hn : ∀ p, 0 ≤ f p) :
    UnitMean P (ℱ s) (density (N.step f) (fun _ => action (intensity a) f)) := by
  refine ⟨fun _ => (exp_pos _).le,fun A hA => ?_⟩
  have e : action (intensity a) f = ∫ p, κ (f p) ∂intensity a := by
    simp only [action,abs_of_nonneg (hn _)]
  simp only [density,exp_sub,e]
  rw [integral_div,N.step_laplace hs hst h hA,mul_div_cancel_right₀ _ (exp_pos _).ne']

lemma exponential (hp : positive) (h : Elementary N positive t s F X V) :
    UnitMean P (ℱ s) (density X V) := by
  induction h with
  | zero s =>
    convert UnitMean.one P ℱ s using 1
    ext ω; simp [density]
  | branch B hB _ _ ih ik =>
    convert UnitMean.piece hB ih ik using 1
    ext ω
    by_cases hω : ω ∈ B <;> simp [density,hω]
  | cons hs hsr _ hf hn _ ih =>
    have h₀ := step_density (N := N) hs hsr hf (hn hp)
    convert h₀.mul ih hsr (((N.step_meas hs hsr hf).neg.sub measurable_const).exp) using 1
    ext ω
    unfold density
    rw [← exp_add]
    congr 1
    ring

theorem moment (hp : positive) (h : Elementary N positive t s F X V)
    {K : ℝ} (hK : ∀ ω, V ω ≤ K) :
    Integrable (fun ω => (density X V ω)^2) P ∧
    (∫ ω, (density X V ω)^2 ∂P) ≤ exp (2*K) := by
  obtain ⟨W,hw⟩ := h.scale (by norm_num : (0:ℝ) ≤ 2)
  have hy := h.exponential hp
  have hz := hw.exponential hp
  have he (ω) : W ω ≤ 4*V ω := by
    rw [← (hw.properties ω).2.2.2,← (h.properties ω).2.2.2,action,action,← integral_const_mul]
    apply integral_mono (hw.properties ω).2.2.1 ((h.properties ω).2.2.1.const_mul 4)
    intro p
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact κ_dbl (abs_nonneg _)
  have hb (ω) : (density X V ω)^2 ≤ exp (2*K) * density (fun w => 2*X w) W ω := by
    unfold density
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only [hK ω,he ω]
  have hi := hz.integrable.const_mul (exp (2*K))
  have hj : Integrable (fun ω => (density X V ω)^2) P := hi.mono'
    (hy.integrable.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb ω)
  refine ⟨hj,(integral_mono hj hi hb).trans_eq ?_⟩
  rw [integral_const_mul,hz.integral,mul_one]

end Elementary
end StableHeat.Poisson
