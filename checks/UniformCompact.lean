import checks.DelayedLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}

theorem compact_uniform {K : Set (Lone T)} (hk : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ X ∈ K, dist (delayed l X) X < ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨F,hF,h⟩ := Metric.totallyBounded_iff.mp hk.totallyBounded _ he
  have hf : ∀ᶠ l in atTop, ∀ Y ∈ F, dist (delayed l Y) Y < ε/3 :=
    (eventually_all_finite hF).mpr fun Y _ => Metric.tendsto_nhds.mp (delayed_limit Y) _ he
  filter_upwards [hf] with l hl X hx
  obtain ⟨Y,hy,hxy⟩ := mem_iUnion₂.mp (h hx)
  have hp := Metric.mem_ball.mp hxy
  have ht := (dist_triangle (delayed l X) (delayed l Y) X).trans
    (add_le_add (delayed_contract l X Y) (dist_triangle _ Y _))
  rw [dist_comm Y X] at ht
  linarith only [ht,hp,hl Y hy]

lemma compact_estimate {K : Set (Lone T)}
    (hs : ∀ X ∈ K, dist (delayed l X) X < ε)
    (hε : 0 < ε) (c : ℝ) (X : Lone T) :
    dist (delayed l X) X ≤
      ε + 2 * max (‖X‖-c) 0 + 2 * Kᶜ.indicator (fun _ => c) X := by
  by_cases h : X ∈ K
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),mul_zero,add_zero]
    exact (hs X h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (le_max_right _ _)))
  rw [indicator_of_mem (mem_compl h)]
  linarith only [hε,delayed_bound l X,le_max_left (‖X‖-c) 0]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.compact_uniform
#print axioms Manuscript.Mesh.compact_estimate

