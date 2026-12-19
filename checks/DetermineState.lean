import checks.SmoothRay

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE
variable {μ ν : SPDE.State} {t s x y T : ℝ} {q : ℚ} {n : ℕ} {φ ψ : ℝ → ℝ}
  {f : ℝ → SPDE.State} {S : Set ℝ} {l : Filter ℝ}

lemma cover_rays : ⋃ n : ℕ, Iic (n:ℝ) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,hn⟩ := exists_nat_ge x
  exact mem_iUnion.mpr ⟨n,hn⟩

lemma gen_rays : (inferInstance : MeasurableSpace ℝ) =
    MeasurableSpace.generateFrom (⋃ a : ℚ, {Iic (a:ℝ)}) :=
  Real.borel_eq_generateFrom_Iic_rat

lemma determine_state (h : ∀ q n, eval μ (rayTest q n) = eval ν (rayTest q n)) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure ℝ) = (ν : Measure ℝ)
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (n:ℝ))
    gen_rays Real.isPiSystem_Iic_rat cover_rays ?_ (fun _ => measure_ne_top _ _) ?_
  · exact fun i => mem_iUnion.mpr ⟨(i:ℚ),by simp⟩
  intro A hA
  obtain ⟨q,hq⟩ := mem_iUnion.mp hA
  rw [mem_singleton_iff.mp hq]
  have he := tendsto_nhds_unique_of_eventuallyEq (ray_limit μ q) (ray_limit ν q)
    (Eventually.of_forall (h q))
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp he

lemma ray_read {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → SPDE.State}
    (hm : ∀ q n, Measurable fun w => eval (Y w) (rayTest q n)) (q : ℚ) :
    Measurable fun w => (Y w : Measure ℝ) (Iic (q:ℝ)) := by
  have he := measurable_of_tendsto_metrizable (hm q)
    (tendsto_pi_nhds.mpr fun w => ray_limit (Y w) q)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using he.ennreal_ofReal

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cover_rays
#print axioms Manuscript.Mesh.gen_rays
#print axioms Manuscript.Mesh.determine_state
#print axioms Manuscript.Mesh.ray_read

