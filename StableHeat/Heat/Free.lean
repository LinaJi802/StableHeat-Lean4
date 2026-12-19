import StableHeat.Heat.Kernel

/-! Free heat evolutions bounding the nonlinear solutions. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Topology Filter

abbrev SpaceTime := ℝ → ℝ → ℝ
def size (t : ℝ) := 1 + (√t)⁻¹

lemma size_ge (t) : 1 ≤ size t := le_add_of_nonneg_right (by positivity)
lemma size_pos (t) : 0 < size t := zero_lt_one.trans_le (size_ge _)

structure Free (Q : SpaceTime) : Prop where
  meas : Measurable (Function.uncurry Q)
  nonneg : ∀ t > 0, ∀ x, 0 ≤ Q t x
  growth : ∃ C ≥ 0, ∀ t > 0, ∀ x, Q t x ≤ C * size t
  advance : ∀ {r t}, 0 < r → r ≤ t → ∀ x, P (t-r) (Q r) x = Q t x

def datum (f : ℝ → ℝ) (t : ℝ) := P t f
def point (L : ℝ) (t x : ℝ) := L * K t x

namespace Free
variable {Q R : SpaceTime} {s t : ℝ}
lemma bb (h : Free Q) (ht : 0 < t) : BB (Q t) := by
  obtain ⟨C,_,hC⟩ := h.growth
  exact BB.of_nonneg (slice h.meas t) (h.nonneg t ht) (hC t ht)

lemma scale {c : ℝ} (h : Free Q) (hc : 0 ≤ c) : Free (fun t x => c * Q t x) := by
  obtain ⟨C,hC,hb⟩ := h.growth
  refine ⟨measurable_const.mul h.meas,
    fun t ht x => mul_nonneg hc (h.nonneg t ht x),⟨c*C,mul_nonneg hc hC,?_⟩,?_⟩
  · intro t ht x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb t ht x) hc
  · intro r t hr hrt x
    rw [P_scale,h.advance hr hrt]

lemma add (h : Free Q) (k : Free R) : Free (fun t x => Q t x + R t x) := by
  obtain ⟨C,hC,hb⟩ := h.growth
  obtain ⟨D,hD,hd⟩ := k.growth
  refine ⟨h.meas.add k.meas,
    fun t ht x => add_nonneg (h.nonneg t ht x) (k.nonneg t ht x),
    ⟨C+D,add_nonneg hC hD,?_⟩,?_⟩
  · intro t ht x
    rw [add_mul]
    exact add_le_add (hb t ht x) (hd t ht x)
  · intro r t hr hrt x
    rw [P_add (h.bb hr) (k.bb hr),h.advance hr hrt,k.advance hr hrt]

lemma of_function {f : ℝ → ℝ} (hf : BB f) (hn : ∀ x, 0 ≤ f x) : Free (datum f) := by
  obtain ⟨C,hC⟩ := hf.bound
  have c : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨param_P (F := fun _ => f) measurable_fst measurable_snd
    (hf.meas.comp measurable_snd),fun _ _ _ => P_nonneg hn _ _,⟨C,c,?_⟩,?_⟩
  · intro t _ x
    exact ((le_abs_self _).trans (P_bound hC t x)).trans
      (le_mul_of_one_le_right c (size_ge t))
  · intro r t hr hrt x
    unfold datum
    rw [semigroup hf (sub_nonneg.mpr hrt) hr.le,sub_add_cancel]

lemma constant {C : ℝ} (hC : 0 ≤ C) : Free (fun _ _ => C) := by
  simpa only [datum,P_const] using
    (show Free (fun t x => P t (fun _ => C) x) from of_function (BB.const C) (fun _ => hC))

lemma kernel : Free K := by
  refine ⟨K_meas,fun _ ht x => (K_pos ht x).le,⟨Form.Z,Form.Z_pos.le,?_⟩,?_⟩
  · intro t ht x
    apply (K_bound ht x).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) Form.Z_pos.le
  · intro r t hr hrt x
    simpa using P_K (sub_nonneg.mpr hrt) hr x 0

lemma of_point {L : ℝ} (h : 0 ≤ L) : Free (point L) := kernel.scale h

lemma of_measure (μ : Measure ℝ) [IsFiniteMeasure μ] : Free (convolution μ) := by
  refine ⟨conv_meas μ,fun _ ht => conv_nonneg μ ht,
    ⟨μ.real univ * Form.Z, mul_nonneg measureReal_nonneg Form.Z_pos.le,?_⟩,?_⟩
  · intro t ht x
    apply (conv_bound μ ht x).trans
    rw [div_eq_mul_inv,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg measureReal_nonneg Form.Z_pos.le)
  · intro r t hr hrt x
    rw [P_conv μ (sub_nonneg.mpr hrt) hr,sub_add_cancel]

lemma shift (h : Free Q) (hs : 0 ≤ s) : Free (fun t => Q (t+s)) := by
  obtain ⟨C,hC,hb⟩ := h.growth
  refine ⟨h.meas.comp (show Measurable (fun w : ℝ × ℝ => (w.1+s,w.2)) from by fun_prop),
    fun t ht => h.nonneg _ (by linarith),⟨C,hC,?_⟩,?_⟩
  · intro t ht x
    apply (hb _ (by linarith : 0 < t+s) x).trans
    unfold size
    gcongr
    linarith
  · intro r t hr hrt x
    simpa only [add_sub_add_right_eq_sub] using
      h.advance (by linarith : 0 < r+s) (by linarith : r+s ≤ t+s) x

end Free
end StableHeat.Heat
