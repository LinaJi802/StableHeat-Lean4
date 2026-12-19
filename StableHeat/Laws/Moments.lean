import StableHeat.Heat.Borel
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Univariate moment uniqueness with a bounded weight. -/
noncomputable section
namespace StableHeat.Laws
open Set Real MeasureTheory Filter Topology Heat
open scoped Polynomial

variable {α : Type*} [MeasurableSpace α] {F Y : α → ℝ} {μ ν : Measure α}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

structure Observable (F : α → ℝ) : Prop where
  meas : Measurable F
  mem : ∀ x, F x ∈ Icc (0:ℝ) 1

namespace Observable
lemma one : Observable (fun _ : α => 1) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

lemma mul (hF : Observable F) (hY : Observable Y) : Observable (fun x => F x*Y x) :=
  ⟨hF.meas.mul hY.meas,fun x => ⟨mul_nonneg (hF.mem x).1 (hY.mem x).1,
    (mul_le_of_le_one_left (hY.mem x).1 (hF.mem x).2).trans (hY.mem x).2⟩⟩

lemma int (h : Observable F) (μ : Measure α) [IsFiniteMeasure μ] : Integrable F μ :=
  .of_bound h.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.mem _).1]; exact (h.mem _).2)

lemma control (hF : Observable F) (x) {b B : ℝ} (hb : |b| ≤ B) : ‖F x * b‖ ≤ B := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hF.mem _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hF.mem x).2).trans hb

lemma continuous_int (hF : Observable F) (hY : Observable Y) {f : ℝ → ℝ}
    (hf : Continuous f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun x => F x*f (Y x)) μ := by
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0:ℝ) 1))
  refine .of_bound (hF.meas.mul (hf.measurable.comp hY.meas)).aestronglyMeasurable B
    (ae_of_all _ fun x => hF.control x ?_)
  rw [← Real.norm_eq_abs]
  exact hb _ (hY.mem x)

lemma convergence (hF : Observable F) (hY : Observable Y) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {B : ℝ} (hm : ∀ n, Measurable (f n)) (hb : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f n x| ≤ B)
    (ht : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (μ : Measure α) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, F x * f n (Y x) ∂μ) atTop (𝓝 (∫ x, F x * g (Y x) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hF.meas.mul ((hm n).comp hY.meas)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => hF.control x (hb n _ (hY.mem _)))
    (ae_of_all _ fun x => (ht _ (hY.mem x)).const_mul _)

end Observable

def Moments (μ ν : Measure α) (F Y : α → ℝ) : Prop :=
  ∀ n : ℕ, (∫ x, F x * (Y x)^n ∂μ) = ∫ x, F x * (Y x)^n ∂ν

namespace Moments
variable (h : Moments μ ν F Y) (hF : Observable F) (hY : Observable Y)
include h hF hY

lemma poly (p : ℝ[X]) :
    (∫ x, F x * p.eval (Y x) ∂μ) = ∫ x, F x * p.eval (Y x) ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,mul_add]
    rw [integral_add (hF.continuous_int hY p.continuous μ) (hF.continuous_int hY q.continuous μ),
      integral_add (hF.continuous_int hY p.continuous ν) (hF.continuous_int hY q.continuous ν),hp,hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,mul_left_comm (F _) a,integral_const_mul,h n]

lemma continuous {g : ℝ → ℝ} (hg : Data g) (hc : Continuous g) :
    (∫ x, F x * g (Y x) ∂μ) = ∫ x, F x * g (Y x) ∂ν := by
  obtain ⟨B,hb⟩ := hg.bound
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  choose p hp using fun n => exists_polynomial_near_of_continuousOn 0 1 g hc.continuousOn _ (hd n)
  let f := fun n x => (p n).eval x
  have hf n : Measurable (f n) := (p n).continuous.measurable
  have hB (n) (x) (hx : x ∈ Icc (0:ℝ) 1) : |f n x| ≤ 1+B := by
    have hd' : d n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have e := (hp n x hx).le.trans hd'
    unfold f
    simpa only [sub_add_cancel] using (abs_add_le ((p n).eval x - g x) (g x)).trans
      (add_le_add e (hb x))
  have ht (x) (hx : x ∈ Icc (0:ℝ) 1) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) fun n => ?_
    rw [Real.dist_eq]
    exact (hp n x hx).le
  exact tendsto_nhds_unique ((hF.convergence hY hf hB ht μ).congr'
    (.of_forall fun n => h.poly hF hY (p n))) (hF.convergence hY hf hB ht ν)

lemma borel {g : ℝ → ℝ} (hg : Data g) :
    (∫ x, F x * g (Y x) ∂μ) = ∫ x, F x * g (Y x) ∂ν := by
  refine Data.induction (R := fun g => (∫ x, F x * g (Y x) ∂μ) =
    ∫ x, F x * g (Y x) ∂ν) (fun _ => h.continuous hF hY) ?_ hg
  intro f g B hf _ hb hl ih
  have hv (m : Measure α) [IsFiniteMeasure m] := hF.convergence hY
    (fun n => (hf n).meas) (B := B) (fun n x _ => hb n x) (fun x _ => hl x) m
  exact tendsto_nhds_unique ((hv μ).congr' (.of_forall ih)) (hv ν)

lemma restrict {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in Y ⁻¹' s, F x ∂μ) = ∫ x in Y ⁻¹' s, F x ∂ν := by
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Data g := ⟨⟨measurable_const.indicator hs,1,fun x => by
    by_cases hx : x ∈ s <;> simp [g,hx]⟩,indicator_nonneg (fun _ _ => zero_le_one)⟩
  have he : (fun x => F x * g (Y x)) = (Y ⁻¹' s).indicator F := by
    ext x
    by_cases hx : Y x ∈ s <;> simp [g,hx]
  simpa only [he,integral_indicator (hY.meas hs)] using h.borel hF hY hg

end Moments
end StableHeat.Laws
