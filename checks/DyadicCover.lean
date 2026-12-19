import checks.SquareGrid
import checks.CommonModulus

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

def step (l : ℕ) := (2:ℝ)⁻¹ ^ l
def count (l : ℕ) : ℤ := l * 2^l
def cells (T : ℝ) (l : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ioc 0 ⌈T / step l⌉ ×ˢ Finset.Ioc (-count l) (count l)

lemma step_pos (l) : 0 < step l := by unfold step; positivity

lemma step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma count_width (l) : (count l : ℝ) * step l = l := by
  simp [count,step,inv_pow]

lemma row_range (hh : 0 < h) :
    ⌈x/h⌉ ∈ Finset.Ioc k b ↔ x ∈ Ioc ((k:ℝ)*h) ((b:ℝ)*h) := by
  rw [Finset.mem_Ioc,Int.lt_ceil,Int.ceil_le,lt_div_iff₀ hh,div_le_iff₀ hh]
  rfl

lemma covered_grid (T l) (z : ℝ × ℝ) :
    z ∈ covered (step l) (cells T l) ↔
    z.1 ∈ Ioc (0:ℝ) (⌈T / step l⌉ * step l) ∧ z.2 ∈ Ioc (-(l:ℝ)) l := by
  simp only [covered,mem_ofPred_eq,index,cells,Finset.mem_product,row_range (step_pos l),
    Int.cast_zero,zero_mul,Int.cast_neg,neg_mul,count_width]

lemma covers_band (hz : z ∈ band T) (hy : z.2 ∈ Ioc (-(l:ℝ)) l) :
    z ∈ covered (step l) (cells T l) := by
  have hu := (div_le_iff₀ (step_pos l)).mp (Int.le_ceil (T / step l))
  exact (covered_grid T l z).mpr ⟨⟨(band_mem.mp hz).1,(band_mem.mp hz).2.trans hu⟩,hy⟩

lemma covers_eventually (hz : z ∈ band T) :
    ∀ᶠ l in atTop, z ∈ covered (step l) (cells T l) :=
  (box_covers z).mono fun _ h => covers_band hz h.2

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.step_pos
#print axioms Manuscript.Mesh.step_limit
#print axioms Manuscript.Mesh.count_width
#print axioms Manuscript.Mesh.row_range
#print axioms Manuscript.Mesh.covered_grid
#print axioms Manuscript.Mesh.covers_band
#print axioms Manuscript.Mesh.covers_eventually

