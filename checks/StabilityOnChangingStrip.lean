import checks.HeatOnChangingStrip
import checks.DCTMovingBound

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

def fieldGap (a d : ℝ) (μ ν : State) (z : ℝ × ℝ) :=
  ∫ w, |panel (Cut.density a d μ) w z - panel (Cut.density a d ν) w z| ∂base a

lemma gap_cap {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν : State)
    (ht : 0 < t) (x : ℝ) :
    fieldGap a d μ ν (t,x) ≤ block 0 univ μ (t,x) + block 0 univ ν (t,x) := by
  have h1 := Cut.density_budget ha hd μ ht x
  have h2 := Cut.density_budget ha hd ν ht x
  have hh : t ∈ (univ : Set ℝ) ∩ Ioi 0 := ⟨mem_univ _,ht⟩
  simp only [fieldGap,panel,block,ite_eq_left hh,sub_zero]
  refine (integral_mono (h1.int.sub h2.int).abs (h1.int.add h2.int) fun w => ?_).trans ?_
  · simpa only [Pi.sub_apply,Pi.add_apply,abs_of_nonneg (Cut.density_nn _ _ _ _ _ _)]
      using abs_sub (Cut.density a d μ t w x) (Cut.density a d ν t w x)
  rw [integral_add' h1.int h2.int]
  exact add_le_add h1.le h2.le

lemma gap_meas (a d : ℝ) (μ ν : State) : Measurable (fieldGap a d μ ν) :=
  mdelta (F := fun z w => panel (Cut.density a d μ) w z)
    (G := fun z w => panel (Cut.density a d ν) w z)
    ((mpanel (Cut.predictable _ _ _)).comp measurable_swap)
    ((mpanel (Cut.predictable _ _ _)).comp measurable_swap)

/-- Spatial integration of the pointwise stability estimate, including times near zero. -/
theorem spacetime_stability (ha : a ∈ Ioo (1:ℝ) 2) (hd : ∀ n, 0 < D n)
    (h : Tendsto U atTop (𝓝 μ)) (T : ℝ) :
    Tendsto (fun n => ∫ w, delta (strip T) (panel (Cut.density a (D n) (U n)) w)
      (panel (Cut.density a (D n) μ) w) ∂base a) atTop (𝓝 0) := by
  have hi n := ((cut_panel ha (hd n) (U n) T).int.sub (cut_panel ha (hd n) μ T).int).abs
  have he n : (∫ w, delta (strip T) (panel (Cut.density a (D n) (U n)) w)
      (panel (Cut.density a (D n) μ) w) ∂base a) =
      ∫ z, fieldGap a (D n) (U n) μ z ∂strip T :=
    (integral_prod_symm _ (hi n)).symm.trans (integral_prod _ (hi n))
  simp_rw [he]
  refine vanish_under_moving_bound (F := fun n => fieldGap a (D n) (U n) μ)
    (fun n => (hi n).integral_prod_left) (fun n => block_int T 0 MeasurableSet.univ (U n))
    (block_int T 0 MeasurableSet.univ μ) (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    (block_nn _ _ _) (fun n => ?_) ?_ (initial_l1 h T)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact gap_cap ha (hd n) _ _ hz.1 z.2
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (l := atTop)
    (fun n => gap_meas a (D n) (U n) μ) measurable_const)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Cut.density_stability ha hd h ht.1

end StableHeat.Joint

#print axioms StableHeat.Joint.gap_cap
#print axioms StableHeat.Joint.gap_meas
#print axioms StableHeat.Joint.spacetime_stability

