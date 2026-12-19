import checks.MassWindow

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

def surround (x r : ℝ) (n : ℕ) := Loeb.thick (cell x r) n
def covered (x r : ℝ) (u : States) :=
  ∀ n, 3 * net u / 4 ≤ localTest (surround x r n) u

lemma surround_bound (x r n y) : |surround x r n y| ≤ 1 := by
  change |((thickenedIndicator (δ := (1:ℝ) / (n+1)) Nat.one_div_pos_of_nat (cell x r) y : ℝ≥0) : ℝ)| ≤ 1
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast thickenedIndicator_le_one (δ := (1:ℝ) / (n+1)) Nat.one_div_pos_of_nat (cell x r) y

lemma surround_bb (x r n) : BB (surround x r n) :=
  ⟨(surround x r n).continuous.measurable,1,surround_bound x r n⟩

lemma local_cont (x r n) : Continuous (localTest (surround x r n)) := by
  have h := eval_continuous (surround x r n).continuous (surround_bound x r n)
  exact (h.comp continuous_fst).sub (h.comp continuous_snd)

lemma center_limit (ho : Ordered u) (x r : ℝ) :
    Tendsto (fun n => localTest (surround x r n) u) atTop (𝓝 (centerMass x r u)) := by
  let D := (u.1 : Measure ℝ) - (u.2 : Measure ℝ)
  have he (n : ℕ) : localTest (surround x r n) u = ∫ y, surround x r n y ∂D :=
    difference_integral ho (surround_bb ..)
  have hl : Tendsto (fun n => ∫ y, surround x r n y ∂D) atTop (𝓝 (D.real (cell x r))) :=
    tendsto_integral_thickenedIndicator_of_isClosed D isClosed_Icc
      (δs := fun n => (1:ℝ)/(n+1)) (fun _ => Nat.one_div_pos_of_nat)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hl.congr' (.of_forall fun n => (he n).symm)

lemma center_bound (ho : Ordered u) (x r : ℝ) (n : ℕ) :
    centerMass x r u ≤ localTest (surround x r n) u := by
  let D := (u.1 : Measure ℝ) - (u.2 : Measure ℝ)
  have he (n : ℕ) : localTest (surround x r n) u = ∫ y, surround x r n y ∂D :=
    difference_integral ho (surround_bb ..)
  rw [he]
  change D.real (cell x r) ≤ _
  rw [← integral_indicator_one (show MeasurableSet (cell x r) from measurableSet_Icc)]
  apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Icc)
    (surround_bb ..).integrable
  intro y
  change (cell x r).indicator (1 : ℝ → ℝ) y ≤ _
  by_cases hy : y ∈ cell x r
  · rw [indicator_of_mem hy,Pi.one_apply]
    exact le_of_eq (by
      change (1:ℝ) = ((thickenedIndicator (δ := (1:ℝ)/(n+1))
        Nat.one_div_pos_of_nat (cell x r) y : ℝ≥0) : ℝ)
      rw [thickenedIndicator_one _ _ hy,NNReal.coe_one])
  · rw [indicator_of_notMem hy]
    exact NNReal.coe_nonneg _

lemma covered_iff (ho : Ordered u) : covered x r u ↔ insideBall x r u :=
  ⟨fun h => ge_of_tendsto (center_limit ho x r) (.of_forall h),
    fun h n => (show 3 * net u / 4 ≤ centerMass x r u from h).trans (center_bound ho x r n)⟩

lemma covered_right (h : ∀ q, covered x r (X (checkTime 0 T q)))
    (hc : regularPair X) (ht : t ∈ Icc 0 T) : covered x r (X t) := by
  intro n
  have hl := IsRightContinuous.continuous_comp hc (local_cont x r n)
  have hn := IsRightContinuous.continuous_comp hc
    (show Continuous (fun u => 3 * net u / 4) by have := net_cont;fun_prop)
  refine sub_nonneg.mp (check_right
    (f := fun v => localTest (surround x r n) (X v) - 3 * net (X v) / 4) le_rfl ht
    (hl.sub hn) (fun q => sub_nonneg.mpr (h q n)))


end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.center_limit
#print axioms StableHeat.Cut.Concentration.center_bound
#print axioms StableHeat.Cut.Concentration.covered_iff
#print axioms StableHeat.Cut.Concentration.covered_right

