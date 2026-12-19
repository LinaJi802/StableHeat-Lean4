import StableHeat.Poisson.Add

/-! An elementary signed integrand has a positive and a negative part.
The two centered outputs are compared by their modulars. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F : Field Ω} {X V : Ω → ℝ} {b : Prop}

namespace Elementary

theorem parts (h : Elementary N b t s F X V) :
    ∃ G H Y Z U W, Elementary N True t s G Y U ∧ Elementary N True t s H Z W ∧
      (X =ᵐ[P] fun ω => Y ω - Z ω) ∧ (∀ ω, U ω + W ω = V ω) := by
  induction h with
  | zero s =>
    refine ⟨_,_,_,_,_,_,.zero s,.zero s,?_,?_⟩ <;> simp
  | branch B hB _ _ ih ik =>
    obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨_,_,_,_,_,_,k₁,k₂,k₃,k₄⟩ := ik
    refine ⟨_,_,_,_,_,_,.branch B hB h₁ k₁,.branch B hB h₂ k₂,?_,?_⟩
    · filter_upwards [h₃,k₃] with ω he he'
      by_cases hw : ω ∈ B <;> simp [hw,he,he']
    · intro ω
      by_cases hw : ω ∈ B
      · simp only [piecewise_eq_of_mem _ _ _ hw]; exact h₄ _
      · simp only [piecewise_eq_of_notMem _ _ _ hw]; exact k₄ _
  | @cons s r F X V hs hr ht f hf _ _ ih =>
    obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := ih
    let g := fun p => max (f p) 0
    let k := fun p => max (-f p) 0
    have hg : Slab a s r g := hf.comp (g := fun x => max x 0) (by fun_prop) (by simp)
    have hk : Slab a s r k := hf.comp (g := fun x => max (-x) 0) (by fun_prop) (by simp)
    refine ⟨_,_,_,_,_,_,.cons hs hr ht hg (fun _ _ => le_max_right _ _) h₁,
      .cons hs hr ht hk (fun _ _ => le_max_right _ _) h₂,?_,?_⟩
    · have e : (fun p => g p + -1*k p) = f := by
        ext p; unfold g k; rcases le_total 0 (f p) with hp|hp
        · simp [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
        · simp [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]
      filter_upwards [N.step_add hs hr hg (hk.mul (-1)),h₃] with ω he he'
      rw [e,Noise.step_scale] at he
      rw [he,he']; ring
    · have e : (fun p => κ |g p| + κ |k p|) = (fun p => κ |f p|) := by
        ext p; unfold g k; rcases le_total 0 (f p) with hp|hp
        · simp [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
        · simp [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]
      intro ω
      rw [add_add_add_comm,h₄]
      simp only [action,← integral_add hg.cost hk.cost,e]

variable [IsProbabilityMeasure P]
lemma action_integrable (h : Elementary N b t s F X V) : Integrable V P := by
  induction h with
  | zero => exact integrable_zero _ _ _
  | branch B hB _ _ ih ik =>
    exact Integrable.piecewise (ℱ.le _ _ hB).nullMeasurableSet ih.integrableOn ik.integrableOn
  | cons _ _ _ _ _ _ ih => exact (integrable_const _).add ih

lemma neg_bound (x ε : ℝ) (hε : 0 < ε) : -x ≤ ε + ε⁻¹ * κ x := by
  rcases le_total 0 x with hx|hx
  · exact (neg_nonpos.mpr hx).trans (add_nonneg hε.le (mul_nonneg (by positivity) (κ_nn _)))
  rw [← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀ hε]
  unfold κ
  nlinarith [quadratic_le_exp_of_nonneg (neg_nonneg.mpr hx),sq_nonneg (x+ε)]

lemma L1_positive (h : Elementary N True t s F X V) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, |X ω| ∂P) ≤ 2*ε + 2*(1+ε⁻¹)*(∫ ω, V ω ∂P) := by
  have hi := h.centered.1
  have hv := h.action_integrable
  have he := (h.exponential trivial)
  have hx : (∫ ω, X ω ∂P) = 0 := by simpa using h.centered.2 _ MeasurableSet.univ
  have ht : Integrable (fun ω => κ (X ω+V ω)) P := by
    simp only [κ,neg_add_rev,add_comm (-V _),← sub_eq_add_neg]
    exact (he.integrable.sub (integrable_const _)).add (hi.add hv)
  have hk : (∫ ω, κ (X ω+V ω) ∂P) = ∫ ω, V ω ∂P := by
    have e : (fun ω => κ (X ω+V ω)) =
        (fun ω => density X V ω - 1 + (X ω+V ω)) := by
      ext ω; unfold κ density; rw [neg_add,sub_eq_add_neg (-X ω)]
    rw [e]
    change (∫ ω, (density X V - (fun _ : Ω => (1:ℝ)) + (X+V)) ω ∂P) = _
    rw [integral_add' (he.integrable.sub (integrable_const _)) (hi.add hv),
      integral_sub' he.integrable (integrable_const _),integral_add' hi hv,he.integral,hx,
      integral_const,probReal_univ,one_smul]; ring
  have hc := integrable_const (μ := P) ε
  refine (integral_mono hi.abs (hi.add (((hc.add hv).add (ht.const_mul ε⁻¹)).const_mul 2))
    (fun ω => ?_)).trans_eq ?_
  · simp only [Pi.add_apply]
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [neg_bound (X ω+V ω) ε hε]
    · have := h.nn ω
      have : 0 ≤ ε⁻¹*κ (X ω+V ω) := mul_nonneg (by positivity) (κ_nn _)
      linarith
  · rw [integral_add' hi (((hc.add hv).add (ht.const_mul ε⁻¹)).const_mul 2),
      integral_const_mul,integral_add' (hc.add hv) (ht.const_mul _),integral_add' hc hv,
      integral_const_mul,integral_const,probReal_univ,one_smul,hk,hx]
    ring

end Elementary
end StableHeat.Poisson
