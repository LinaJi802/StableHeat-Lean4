import checks.UniformCompact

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
variable [IsProbabilityMeasure P] {K : Set (Lone T)}

def displacement (l : ℕ) (X : Lone T) := dist (delayed l X) X

lemma displacement_meas (T l) : Measurable (displacement l : Lone T → ℝ) :=
  ((delayed_cont l).dist continuous_id').measurable

lemma compact_miss (hm : Measurable F) (hk : IsCompact K) (hc : 0 < c)
    (hp : P.real {w | F w ∉ K} ≤ ε/8/c) :
    Budget P (fun w => Kᶜ.indicator (fun _ => c) (F w)) (ε/8) := by
  have hs : MeasurableSet (F ⁻¹' Kᶜ) := hm hk.isClosed.measurableSet.compl
  have hv : Budget P ((F ⁻¹' Kᶜ).indicator (fun _ => c)) (ε/8) := by
    refine ⟨ae_of_all _ (indicator_nonneg fun _ _ => hc.le),
      (integrable_const _).indicator hs,?_⟩
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
    exact (le_div_iff₀ hc).mp hp
  exact hv.transfer (ae_of_all _ fun _ => by classical simp [indicator_apply])

lemma compact_budget (hm : Measurable F) (hk : IsCompact K)
    (hc : 0 < c) (hε : 0 < ε) (hp : P.real {w | F w ∉ K} ≤ ε/8/c)
    (hi : Budget P (fun w => max (‖F w‖-c) 0) (ε/8))
    (hs : ∀ X ∈ K, dist (delayed l X) X < ε/2) :
    Budget P (fun w => displacement l (F w)) ε := by
  have hr := Budget.constant P (half_pos hε).le
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_mul] at hr
  have hh := compact_miss hm hk hc hp
  have ht : (0:ℝ) ≤ 2 := by norm_num
  refine (((hr.add (hi.scale ht)).add (hh.scale ht)).bigger (le_of_eq (by ring))).mono
    ((displacement_meas _ _).comp hm) (ae_of_all _ fun _ => dist_nonneg) ?_
  exact ae_of_all _ fun _ => compact_estimate hs (half_pos hε) c _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.displacement_meas
#print axioms Manuscript.Mesh.compact_miss
#print axioms Manuscript.Mesh.compact_budget

