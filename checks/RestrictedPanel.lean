import checks.PredictableVersion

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

lemma minTime_pred (ℱ : Filtration ℝ m) (s : ℝ) :
    @Measurable (Ω × ℝ × ℝ) (ℝ × Ω) ((ℱ s).prod inferInstance) (SPDE.pred ℱ)
      (fun z => (min z.2.1 s,z.1)) := by
  let _ := ℱ s
  refine measurable_generateFrom ?_
  rintro _ ⟨r,A,hA,rfl⟩
  by_cases h : r < s
  · have he : (fun z : Ω × ℝ × ℝ => (min z.2.1 s,z.1)) ⁻¹' (Ioi r ×ˢ A) =
        A ×ˢ (Ioi r ×ˢ univ) := by ext; simp [lt_min_iff,h,and_comm]
    rw [he]
    exact (ℱ.mono h.le _ hA).prod (measurableSet_Ioi.prod MeasurableSet.univ)
  · have he : (fun z : Ω × ℝ × ℝ => (min z.2.1 s,z.1)) ⁻¹' (Ioi r ×ˢ A) = ∅ := by
      ext
      simp [lt_min_iff,h]
    rw [he]
    exact MeasurableSet.empty

def beforeTime (s : ℝ) (f : ℝ × ℝ → ℝ) :=
  {z : ℝ × ℝ | z.1 ≤ s}.indicator f

lemma known_panel (hu : SPDE.Predictable ℱ u) (s) :
    @Measurable (Ω × ℝ × ℝ) ℝ ((ℱ s).prod inferInstance) inferInstance
      (uncurry (fun w => beforeTime s (Joint.panel u w))) := by
  have ht := minTime_pred ℱ s
  let _ := SPDE.pred ℱ
  let _ := ℱ s
  have h : Measurable (fun z : Ω × ℝ × ℝ => u (min z.2.1 s) z.1 z.2.2) :=
    Measurable.comp hu (ht.prodMk measurable_snd.snd)
  convert h.indicator (measurableSet_le measurable_snd.fst (measurable_const (a := s))) using 1
  ext z
  by_cases hz : z.2.1 ≤ s
  · simp [uncurry,beforeTime,Joint.panel,hz]
  · simp [uncurry,beforeTime,hz]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.minTime_pred
#print axioms Manuscript.Mesh.known_panel

