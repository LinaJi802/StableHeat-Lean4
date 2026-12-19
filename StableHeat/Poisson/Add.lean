import StableHeat.Poisson.Refine

/-! Addition in the dominated closure, including different localizations. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y V : Ω → ℝ} {b c : Prop}

lemma κ_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : κ x ≤ κ y := by
  refine inc_of_hasDeriv hy (by unfold κ; fun_prop) ?_
  intro z hz
  refine ⟨_,(((hasDerivAt_id' z).neg.exp).sub_const 1).add (hasDerivAt_id' z),?_⟩
  simp only [Pi.neg_apply,mul_neg,mul_one]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx.trans hz.1.le))]

lemma κ_sum (x y : ℝ) : κ |x+y| ≤ 4*(κ |x| + κ |y|) := by
  have hu := (abs_nonneg x).trans (le_max_left _ |y|)
  have he : |x+y| ≤ 2*max |x| |y| :=
    (abs_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (κ_mono (abs_nonneg _) he).trans ((κ_dbl hu).trans ?_)
  gcongr
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (κ_nn _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (κ_nn _)

lemma Elementary.weaken (h : Elementary N b t s F X V) (hc : c → b) :
    Elementary N c t s F X V := by
  induction h with
  | zero => exact .zero _
  | branch B hB _ _ ih ik => exact .branch B hB ih ik
  | cons hs hr ht hf hn _ ih => exact .cons hs hr ht hf (hn ∘ hc) ih

lemma IsIntegral.weaken (h : IsIntegral N b s t F X) (hc : c → b) :
    IsIntegral N c s t F X := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.H,e.Y,e.V,fun n => (e.simple n).weaken hc,e.fieldLimit,e.fieldDom,e.limit,e.dom⟩⟩

theorem IsIntegral.add (h : IsIntegral N b s t F X) (k : IsIntegral N b s t G Y) :
    IsIntegral N b s t (fun ω p => F ω p + G ω p) (fun ω => X ω + Y ω) := by
  obtain ⟨l⟩ := h
  obtain ⟨r⟩ := k
  choose Z W hz hw using fun n => (l.simple n).add (r.simple n)
  refine ⟨⟨fun n ω p => l.H n ω p + r.H n ω p,Z,W,hz,?_,?_,?_,?_⟩⟩
  · filter_upwards [l.fieldLimit,r.fieldLimit] with p h₁ h₂
    exact h₁.add h₂
  · obtain ⟨A,ha,h₁⟩ := l.fieldDom
    obtain ⟨B,hb,h₂⟩ := r.fieldDom
    refine ⟨_,(ha.add hb).const_mul 4,fun n => ?_⟩
    filter_upwards [h₁ n,h₂ n] with p hp hq
    exact (κ_sum _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hp hq) (by norm_num))
  · filter_upwards [l.limit,r.limit,ae_all_iff.mpr hw] with ω h₁ h₂ h₃
    exact (h₁.add h₂).congr' (Eventually.of_forall fun n => (h₃ n).symm)
  · obtain ⟨A,ha,h₁⟩ := l.dom
    obtain ⟨B,hb,h₂⟩ := r.dom
    refine ⟨_,ha.add hb,fun n => ?_⟩
    filter_upwards [h₁ n,h₂ n,hw n] with ω hp hq he
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hp hq)

end StableHeat.Poisson
