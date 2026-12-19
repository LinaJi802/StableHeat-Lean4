import checks.DisjointMartingales
import checks.ShiftedVariation

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

def fullCross (T : ℝ) (D E : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n+1), |D (tick T n (l+1)) - D (tick T n l)| *
    |E (tick T n (l+1)) - E (tick T n l)|

lemma paced_span (h : Paced T R D S) (ht : t ∈ Icc 0 T) : |D t - D 0| ≤ R := by
  obtain ⟨_,_,A,ha,h⟩ := h
  have hb := (abs_nonneg _).trans (h t T ht.1 ht.2 le_rfl).1
  exact (h 0 t le_rfl ht.1 ht.2).1.trans (by linarith only [ha,hb])

def lifted (D : ℝ → ℝ) (R r : ℝ) := D r - (D 0 - R)

lemma paced_lift (h : Paced T R D S) : Paced T R (lifted D R) S := by
  have he := h.sub (paced_flat T (D 0 - R))
  rw [add_zero,Finset.union_empty] at he
  exact he

lemma lifted_fixed (h : Paced T R D S) (ht : t ∈ Icc 0 T) (hc : 2*R ≤ K) :
    cap K (lifted D R t) = lifted D R t := by
  obtain ⟨hu,hv⟩ := abs_le.mp (paced_span h ht)
  unfold lifted
  exact cap_mem ⟨by linarith only [hu],by linarith only [hv,hc]⟩

lemma shake_lift (h : Paced T R D S) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hc : 2*R ≤ K) : shake K (lifted D R) s t = |D t-D s| := by
  rw [shake,lifted_fixed h ht hc,lifted_fixed h hs hc,lifted,lifted,sub_sub_sub_cancel_right]

theorem full_cross_zero (hd : Paced T R D S) (he : Paced T L E S') (ht : 0 ≤ T)
    (hs : Disjoint S S') : Tendsto (fullCross T D E) atTop (𝓝 0) := by
  refine ((paced_lift hd).cross (paced_lift he) ht hs (max (2*R) (2*L))).congr
    (fun n => ?_)
  unfold crossSum fullCross
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  have h₁ := tick_mem ht hl'.le
  have h₂ := tick_mem ht hl'
  rw [shake_lift hd h₁ h₂ (le_max_left ..),shake_lift he h₁ h₂ (le_max_right ..)]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.paced_span
#print axioms StableHeat.Cut.Concentration.paced_lift
#print axioms StableHeat.Cut.Concentration.lifted_fixed
#print axioms StableHeat.Cut.Concentration.shake_lift
#print axioms StableHeat.Cut.Concentration.full_cross_zero

