import StableHeat.Strong.Output

/-! Uniform integrability for the space-time mass of the cutoff densities. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


namespace Run
variable (R : Run a μ d)


include R
lemma averaged_bound (n : ℕ) (T : ℝ) {c : ℝ} (hc : 0 < c) :
    Budget (base a) (fun ω => max (|(∫ z, panel (Cut.density a (d n) μ) ω z ∂strip T)| -
        (spanTime T).real univ * c⁻¹) 0)
      ((spanTime T).real univ * Cut.tailCost a T μ c) := by
  let X := Cut.state a (d n) μ
  let Z := fun q : ℝ × World => mass (X q.1 q.2)
  let G := fun q => max (Z q - c⁻¹) 0
  have hm : Measurable Z := Cut.mass_meas.comp (Cut.mstate _ _ _ measurable_fst measurable_snd)
  have he : ∀ᵐ t ∂spanTime T, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hb : Budget ((spanTime T).prod (base a)) Z ((spanTime T).real univ * mass μ) :=
    Budget.uniform hm (fun _ => mass_nn _) (mass_nn μ)
      (he.mono fun t ht => Cut.mass_moment R.ha (R.hd n) μ ht.1.le)
  have hge : ∀ᵐ r ∂spanTime T, Budget (base a) (fun w => G (r,w)) (Cut.tailCost a T μ c) :=
    he.mono fun _ ht => Cut.excess_budget R.ha (R.hd n) μ ht.1.le ht.2 hc
  have hh : Budget ((spanTime T).prod (base a)) G
      ((spanTime T).real univ * Cut.tailCost a T μ c) := by
    by_cases hT : 0 ≤ T
    · exact Budget.uniform ((hm.sub measurable_const).max measurable_const)
        (fun _ => le_max_right _ _) (by unfold Cut.tailCost; have := mass_nn μ; positivity) hge
    · simp only [spanTime,Ioc_eq_empty_of_le (not_le.mp hT).le,Measure.restrict_empty,
        Measure.zero_prod,measureReal_zero]
      exact ⟨ae_of_all _ fun _ => le_max_right _ _,integrable_zero_measure,by simp⟩
  refine hh.integrate.mono
    (((continuous_abs.measurable.comp (param_integral ((R.strong T).meas n))).sub
      measurable_const).max measurable_const) (ae_of_all _ fun _ => le_max_right _ _) ?_
  have hu := observed_slices (Cut.predictable _ _ _) (Cut.density_nn _ _ _)
    (X := X) (Cut.represents R.ha (R.hd n) μ) T
  filter_upwards [hu,hb.int.prod_left_ae,hh.int.prod_left_ae,(R.strong T).int n]
    with w hw hi hj hk
  have hz : (∫ z, panel (Cut.density a (d n) μ) w z ∂strip T) =
      ∫ r, Z (r,w) ∂spanTime T := by
    rw [integral_prod _ hk]
    exact integral_congr_ae (hw.mono fun _ h => h.total)
  rw [hz,abs_of_nonneg (integral_nonneg (fun _ => mass_nn _))]
  refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
  rw [← smul_eq_mul,← integral_const,← integral_sub hi (integrable_const _)]
  exact integral_mono (hi.sub (integrable_const _)) hj fun _ => le_max_left _ _

lemma averagedUI (T) :
    UI (base a) (fun n w => ∫ z, panel (Cut.density a (d n) μ) w z ∂strip T) := by
  refine ⟨fun n => param_integral ((R.strong T).meas n),fun ε he => ?_⟩
  have hh := (Cut.tail_zero R.ha.1 T μ).const_mul ((spanTime T).real univ)
  rw [mul_zero] at hh
  obtain ⟨c,hc,hb⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).and
    (hh.eventually (ge_mem_nhds he))).exists
  exact ⟨_,mul_nonneg measureReal_nonneg (inv_pos.mpr hc).le,
    fun n => (R.averaged_bound n T hc).bigger hb⟩

end Run
end StableHeat.Joint

