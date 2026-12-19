import StableHeat.Heat.Data
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! A bounded pointwise convergence principle for nonlinear functionals on
nonnegative Borel functions. No linearity or monotonicity is required. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology

inductive Approx : (ℝ → ℝ) → Prop
  | base {f} (h : Continuous f) : Approx f
  | limit {f : ℕ → ℝ → ℝ} {g} (h : ∀ n, Approx (f n))
      (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Approx g

namespace Approx
variable {f g : ℝ → ℝ} {s : Set ℝ}

lemma meas (h : Approx f) : Measurable f := by
  induction h with
  | base h => exact h.measurable
  | limit _ ht ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr ht)

lemma binary (hf : Approx f) (hg : Approx g) {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) :
    Approx (fun x => φ (f x,g x)) := by
  induction hf with
  | base h =>
    induction hg with
    | base k => exact .base (hc.comp (h.prodMk k))
    | limit _ ht ih =>
      exact .limit ih fun x => hc.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (ht x))
  | limit _ ht ih =>
    exact .limit ih fun x => hc.continuousAt.tendsto.comp
      ((ht x).prodMk_nhds tendsto_const_nhds)

lemma closed (h : IsClosed s) : Approx (s.indicator fun _ => (1:ℝ)) := by
  have hp (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  have ht := thickenedIndicator_tendsto_indicator_closure hp
    tendsto_one_div_add_atTop_nhds_zero_nat s
  rw [h.closure_eq,tendsto_pi_nhds] at ht
  refine .limit (f := fun n x => ↑(thickenedIndicator (hp n) s x))
    (fun n => .base (NNReal.continuous_coe.comp (thickenedIndicator (hp n) s).continuous)) ?_
  intro x
  have hx := NNReal.continuous_coe.continuousAt.tendsto.comp (ht x)
  by_cases h' : x ∈ s <;> simpa [h',Function.comp_def] using hx

lemma compl (h : Approx (s.indicator fun _ => (1:ℝ))) :
    Approx (sᶜ.indicator fun _ => (1:ℝ)) := by
  rw [indicator_compl]
  exact binary (.base continuous_const) h (φ := fun z => z.1-z.2) (by fun_prop)

lemma union {t} (h : Approx (s.indicator fun _ => (1:ℝ)))
    (k : Approx (t.indicator fun _ => (1:ℝ))) :
    Approx ((s ∪ t).indicator fun _ => (1:ℝ)) := by
  have he : ((s ∪ t).indicator fun _ => (1:ℝ)) = fun x =>
      max (s.indicator (fun _ => (1:ℝ)) x) (t.indicator (fun _ => (1:ℝ)) x) := by
    ext x
    by_cases h₁ : x ∈ s <;> by_cases h₂ : x ∈ t <;> simp [h₁,h₂]
  rw [he]
  exact binary h k (φ := fun z => max z.1 z.2) (by fun_prop)

lemma indicator (h : MeasurableSet s) : Approx (s.indicator fun _ => (1:ℝ)) := by
  induction s, h using MeasurableSet.induction_on_open with
  | isOpen s hs => simpa only [compl_compl] using (closed hs.isClosed_compl).compl
  | compl _ _ ih => exact ih.compl
  | iUnion f _ _ ih =>
    let U := fun n => ⋃ i ∈ Finset.range n, f i
    have hU (n : ℕ) : Approx ((U n).indicator fun _ => (1:ℝ)) := by
      induction n with
      | zero =>
        have e : U 0 = ∅ := by simp [U]
        rw [e]; exact closed isClosed_empty
      | succ n hn =>
        have e : U (n+1) = f n ∪ U n := by
          ext x
          simp only [U,Finset.range_add_one,Finset.mem_insert,mem_iUnion,mem_union]
          grind
        rw [e]; exact (ih n).union hn
    refine .limit hU fun x => tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ ⋃ i, f i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_gt_atTop i] with n hn
      have h' : x ∈ U n := mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩
      simp [hx,h']
    · refine .of_forall fun n => ?_
      have h' : x ∉ U n := fun hm => hx (by
        obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hm; exact mem_iUnion.mpr ⟨i,hi⟩)
      simp [hx,h']

lemma of_measurable (hm : Measurable f) : Approx f := by
  refine StronglyMeasurable.induction (P := fun g _ => Approx g) ?_ ?_ ?_ f hm.stronglyMeasurable
  · intro c s hs
    have he : (s.indicator fun _ => c) = fun x => c*s.indicator (fun _ => (1:ℝ)) x := by
      ext x; by_cases h : x ∈ s <;> simp [h]
    rw [he]
    exact binary (.base continuous_const) (indicator hs) (φ := fun z => z.1*z.2) (by fun_prop)
  · intro f g _ _ _ _ h k
    exact binary h k (φ := fun z => z.1+z.2) (by fun_prop)
  · intro f g _ _ h k
    exact .limit h k

end Approx

/-- A principle for passing from bounded continuous to bounded Borel tests. -/
theorem Data.induction {R : (ℝ → ℝ) → Prop}
    (base : ∀ f, Data f → Continuous f → R f)
    (lim : ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℝ), (∀ n, Data (f n)) → Data g →
      (∀ n x, |f n x| ≤ B) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      (∀ n, R (f n)) → R g) {g : ℝ → ℝ} (h : Data g) : R g := by
  obtain ⟨B,hb⟩ := h.bound
  have hB := (abs_nonneg _).trans (hb 0)
  let clip := fun x => max 0 (min B x)
  have hc : Continuous clip := by unfold clip; fun_prop
  have hu (x) : |clip x| ≤ B := by
    rw [abs_of_nonneg (show 0 ≤ clip x from le_max_left _ _)]
    exact max_le hB (min_le_left _ _)
  have hd {f} (hf : Approx f) : Data (clip ∘ f) :=
    ⟨⟨hc.measurable.comp hf.meas,B,fun x => hu _⟩,fun _ => le_max_left _ _⟩
  have hr {f} (hf : Approx f) : R (clip ∘ f) := by
    induction hf with
    | base h => exact base _ (hd (.base h)) (hc.comp h)
    | @limit f g h ht ih =>
      exact lim (fun n => clip ∘ f n) (clip ∘ g) B (fun n => hd (h n))
        (hd (.limit h ht)) (fun _ _ => hu _) (fun x => hc.continuousAt.tendsto.comp (ht x)) ih
  have he : clip ∘ g = g := by
    ext x
    exact (show max 0 (min B (g x)) = g x by
      rw [min_eq_right ((le_abs_self _).trans (hb x)),max_eq_right (h.nn x)])
  exact he ▸ hr (Approx.of_measurable h.meas)

end StableHeat.Heat
