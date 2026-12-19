import checks.ApproximationLimits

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

def earlier (j : ℤ × ℤ) : ℤ × ℤ := (j.1-1,j.2)
def left (h : ℝ) (j : ℤ × ℤ) := ((j.1:ℝ)-1)*h
def right (h : ℝ) (j : ℤ × ℤ) := (j.1:ℝ)*h

lemma earlier_mem (j : ℤ × ℤ) (l : ℕ) (z : ℝ × ℝ) :
    z - previous l ∈ cell (step l) (earlier j) ↔ z ∈ cell (step l) j := by
  simp only [cell,mem_prod,earlier,previous,Prod.fst_sub,Prod.snd_sub,sub_zero,
    row,mem_Ioc,Int.cast_sub,Int.cast_one,sub_mul,one_mul]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h₃⟩

lemma earlier_past (h j) (hz : z ∈ cell h (earlier j)) : z.1 ≤ left h j := by
  simpa only [earlier,Int.cast_sub,Int.cast_one,left] using hz.1.2

lemma previous_average (l j f) :
    average f (step l) (previous l) j =
      (∫ z in cell (step l) (earlier j), f z) / step l ^ 2 := by
  classical
  unfold average
  rw [← integral_indicator (cell_meas _ _),← integral_indicator (cell_meas _ (earlier j))]
  conv_rhs => rw [← integral_sub_right_eq_self _ (previous l)]
  simp only [indicator_apply,earlier_mem]

lemma first_average (hf : ∀ z ∉ band T, f z = 0) (l) (hj : j.1 = 1) :
    average f (step l) (previous l) j = 0 := by
  rw [previous_average]
  have he : ∫ z in cell (step l) (earlier j), f z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => hf z ?_
    have ht := earlier_past _ _ hz
    rw [left,hj,Int.cast_one,sub_self,zero_mul] at ht
    exact fun h => (not_lt.mpr ht) (band_mem.mp h).1
  rw [he,zero_div]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.earlier_mem
#print axioms Manuscript.Mesh.earlier_past
#print axioms Manuscript.Mesh.previous_average
#print axioms Manuscript.Mesh.first_average

