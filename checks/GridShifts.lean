import checks.SquareGrid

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

def neigh (h : ℝ) := Icc (-(2*h)) (2*h) ×ˢ Icc (-(2*h)) (2*h)

lemma neigh_meas (h) : MeasurableSet (neigh h) := measurableSet_Icc.prod measurableSet_Icc

lemma neigh_mem : e ∈ neigh h ↔ ‖e‖ ≤ 2*h := by
  simp only [neigh,mem_prod,mem_Icc,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]

lemma neigh_volume (hh : 0 < h) : volume (neigh h) = ENNReal.ofReal (16*h^2) := by
  rw [neigh,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    ← ENNReal.ofReal_mul (show 0 ≤ 2*h - -(2*h) by linarith)]
  congr 1
  ring

lemma row_dist (hx : x ∈ row h k) (hy : y ∈ row h k) : |x-y| ≤ h :=
  abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hy.1,hx.2]⟩

lemma cell_dist (hz : z ∈ cell h j) (hq : q ∈ cell h j) : ‖q-z‖ ≤ h := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (row_dist hq.1 hz.1) (row_dist hq.2 hz.2)

lemma shift_neigh (hr : ‖r‖ ≤ h) (hz : z ∈ cell h j) (hq : q ∈ cell h j) :
    q - r - z ∈ neigh h := by
  rw [neigh_mem,sub_right_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (cell_dist hz hq) hr)

lemma neigh_eventually {V : (ℝ × ℝ) → Prop} (hv : ∀ᶠ e in 𝓝 0, V e)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ e ∈ neigh (b n), V e := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hv
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hδ))] with n hn e he
  refine h ?_
  rw [dist_zero_right]
  exact (neigh_mem.mp he).trans_lt (by linarith)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.neigh_mem
#print axioms Manuscript.Mesh.neigh_volume
#print axioms Manuscript.Mesh.cell_dist
#print axioms Manuscript.Mesh.shift_neigh
#print axioms Manuscript.Mesh.neigh_eventually

