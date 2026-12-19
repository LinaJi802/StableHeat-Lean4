import checks.Projection
import checks.Variation

/-! Pointwise propagation of arbitrary signed bounded Borel data on a
finite positive time interval. A rate only has to be bounded on the interval. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}

structure Regime (s T : ℝ) (V : SpaceTime) : Prop where
  hs : 0 < s
  ht : s ≤ T
  rate : RateOn s T V
  meas : Measurable (Function.uncurry V)

lemma ground_regime (Q : Frame a) (hs : 0 < s) (ht : s ≤ T) :
    Regime s T (Mix.potential a) := by
  refine ⟨hs,ht,Q.rate hs _,?_⟩
  have := Q.W_bd.continuous.measurable
  unfold Function.uncurry Mix.potential
  fun_prop

lemma regular_regime (H : Input a l f) (hs : 0 < s) (ht : s ≤ T) :
    Regime s T (rateAt a l f) := by
  refine ⟨hs,ht,?_,measurable_const.mul (H.mild.meas.pow_const (a-1))⟩
  have he : rateAt a l f = θrate a l 0 f := by
    ext r x; rw [rateAt,θrate,add_zero,slope_self]
  rw [he]
  exact H.rate le_rfl hs T

namespace Regime
variable (H : Regime s T V)
include H

lemma positive : 0 < T := H.hs.trans_le H.ht

lemma solve_nn (hf : Data f) :
    ∃ u, Killed s T V u ∧ u s = f ∧ ∀ r ∈ Icc s T, ∀ x, 0 ≤ u r x := by
  let U := fun r => V (min T (max s r))
  have hm (r) : min T (max s r) ∈ Icc s T :=
    ⟨le_min H.ht (le_max_left _ _),min_le_left _ _⟩
  have he (r) (hr : r ∈ Icc s T) : U r = V r := by
    unfold U
    rw [max_eq_right hr.1,min_eq_right hr.2]
  have hmu : Measurable (Function.uncurry U) :=
    H.meas.comp (show Measurable (fun p : ℝ × ℝ => (min T (max s p.1),p.2)) by fun_prop)
  obtain ⟨C,hC,hb⟩ := H.rate.bound
  have hu : RateOn s T U :=
    ⟨fun _ _ => H.rate.nn _ (hm _),C,hC,fun _ _ => hb _ (hm _)⟩
  have hc : Linear.Clip (fun r => U (r+s)) (datum f) C := by
    refine ⟨Free.of_function hf.toBB hf.nn,hC,?_,fun _ _ => H.rate.nn _ (hm _),?_⟩
    · exact hmu.comp (show Measurable (fun z : ℝ × ℝ => (z.1+s,z.2)) from by fun_prop)
    exact fun r _ y => (hb _ (hm _) y).trans (le_mul_of_one_le_right hC (size_ge r))
  obtain ⟨u,h,hs,hn⟩ := Linear.start hf hc hmu hu
  refine ⟨u,h.seg.congr ?_,hs,hn⟩
  intro r hr x
  simp only [he _ hr]

lemma solve (hf : BB f) : ∃ u, Killed s T V u ∧ u s = f := by
  have ha := abs_data hf
  have h₁ : Data (fun y => f y + |f y|) := ⟨hf.add ha.toBB,
    fun y => by linarith only [neg_le_abs (f y)]⟩
  obtain ⟨u,h,h₀,_⟩ := H.solve_nn h₁
  obtain ⟨v,k,k₀,_⟩ := H.solve_nn ha
  exact ⟨_,h.sub k,by rw [h₀,k₀]; ext; simp⟩

lemma ordered (h : Killed s T V u) (k : Killed s T V v) (he : ∀ x, u s x ≤ v s x) :
    ∀ x, u T x ≤ v T x :=
  h.seg.compare k.seg H.ht H.rate he (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

lemma unique (h : Killed s T V u) (k : Killed s T V v) (he : u s = v s) : u T = v T := by
  ext x
  exact le_antisymm (H.ordered h k (by rw [he]; exact fun _ => le_rfl) x)
    (H.ordered k h (by rw [he]; exact fun _ => le_rfl) x)

end Regime

/-- Gaussian majorant at a single time. -/
def Covered (a s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ y, |f y| ≤ C * wide (Lambda a) s y

lemma Covered.abs (h : Covered a s f) : Covered a s (fun y => |f y|) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun y => by rw [abs_abs]; exact h y⟩

lemma Covered.sub (h : Covered a s f) (k : Covered a s g) :
    Covered a s (fun y => f y-g y) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,add_nonneg hC hD,fun x => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x) (k x))

lemma Covered.family (Q : Frame a) (hs : 0 < s) (k : Killed s T (Mix.potential a) u)
    (h : Covered a s (u s)) : ∃ C, Family Q s T u C := by
  obtain ⟨B,hB,hb⟩ := Q.signed
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨B*D,hs,mul_nonneg hB.le hD,k,fun r hr => hb hs hr.1
    (k.restrict le_rfl hr.2) D hD hd⟩

#print axioms StableHeat.Gap.Regime.solve
#print axioms StableHeat.Gap.Regime.unique
end StableHeat.Gap
