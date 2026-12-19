import checks.ClassicalHeat
import StableHeat.Statement.Absorption

noncomputable section
namespace StableHeat.Smoothing
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a s t : ℝ} {Q u : SpaceTime} {f : ℝ → ℝ} {μ : Measure ℝ}

lemma restart_mild (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hu : Mild a Q u)
    (hs : 0 < s) (ht : s < t) :
    u t = functionV a (u s) (t-s) := by
  have hm := V_mild ha (Free.of_function (hu.within.bb hQ hs) (hu.nn _ hs))
  have he := flow ha hQ hu hs hm (sub_pos.mpr ht)
  rw [sub_add_cancel] at he
  exact he.symm

/-- The classical equation follows from the mild equation at every
positive time. The free part may come from an arbitrary finite measure. -/
theorem mild_classical (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hu : Mild a Q u) :
    Pointwise u (reaction a u) := by
  have h (s) (hs : 0 < s) :=
    (absorption (f := u s) ⟨hu.within.bb hQ hs,hu.nn _ hs⟩ ha).2
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht x
    have hs := half_pos ht
    have hl := half_lt_self ht
    have hh := (h _ hs).cont _ (sub_pos.mpr hl) x
    have hm : ContinuousAt (fun z : ℝ × ℝ => (z.1-t/2,z.2)) (t,x) := by fun_prop
    refine (hh.comp (f := fun z : ℝ × ℝ => (z.1-t/2,z.2)) (x := (t,x)) hm).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hl)] with z hz
    exact congrFun (restart_mild ha hQ hu hs hz) _
  · intro t ht x
    rw [restart_mild ha hQ hu (half_pos ht) (half_lt_self ht)]
    exact (h _ (half_pos ht)).dx _ (sub_pos.mpr (half_lt_self ht)) x
  · intro t ht x
    rw [restart_mild ha hQ hu (half_pos ht) (half_lt_self ht)]
    exact (h _ (half_pos ht)).dxx _ (sub_pos.mpr (half_lt_self ht)) x
  intro t ht x
  have hs := half_pos ht
  have hl := half_lt_self ht
  have hd := ((h _ hs).dt _ (sub_pos.mpr hl) x).comp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one] at hd
  rw [reaction,restart_mild ha hQ hu hs hl]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl] with r hr
  exact congrFun (restart_mild ha hQ hu hs hr) x

open Statement

theorem absorption_equation (ha : a ∈ Ioo (1:ℝ) 2) (hf : BorelData f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (functionV a f 0 = f ∧ Absorbs a (diffuse f) (functionV a f) ∧
      Pointwise (functionV a f) (reaction a (functionV a f))) ∧
    (Absorbs a (diffuseMeasure μ) (measureV a μ) ∧
      Pointwise (measureV a μ) (reaction a (measureV a μ))) := by
  have hs := absorption_function ha hf
  have hm := absorption_measure ha μ
  exact ⟨⟨hs.1,hs.2.1,(absorption (borel_iff.mp hf) ha).2⟩,
    hm.1,mild_classical ha (Free.of_measure μ) (V_mild ha (Free.of_measure μ))⟩

end StableHeat.Smoothing

#print axioms StableHeat.Smoothing.mild_classical
#print axioms StableHeat.Smoothing.absorption_equation

