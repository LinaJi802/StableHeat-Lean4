import StableHeat.Stop.Grid

/-! An adapted strictly increasing clock gives the common mass localization for all test functions. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open SPDE.Grid Function
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω} {N₀ : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {σ : Ω → ℝ} {v b : ℝ}


def elapsed (X : Path Ω) (w : Ω) (t : ℝ) := t + ∫ r in Ioc 0 t, mass (X r w)

omit m in
lemma elapsed_mono (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (w) :
    StrictMonoOn (elapsed X w) (Ici 0) := by
  intro s hs t ht hst
  exact add_lt_add_of_lt_of_le hst (setIntegral_mono_set (along_mass (hc w) le_rfl t)
    (ae_of_all _ fun _ => mass_nn _) (ae_of_all _ fun _ hx => Ioc_subset_Ioc_right hst.le hx))

omit m in
lemma elapsed_reaches (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (n : ℕ) (w) :
    ∃ r ∈ Icc (0:ℝ) n, elapsed X w r = n := by
  have hi := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (along_mass (hc w) le_rfl n))
  have hm : ContinuousOn (elapsed X w) (Icc 0 n) := continuousOn_id.add hi
  have hz : elapsed X w 0 = 0 := by simp [elapsed]
  have hp : (n : ℝ) ∈ Icc (elapsed X w 0) (elapsed X w n) :=
    ⟨hz.trans_le (Nat.cast_nonneg _),le_add_of_nonneg_right (integral_nonneg fun _ => mass_nn _)⟩
  exact intermediate_value_Icc (Nat.cast_nonneg n) hm hp

lemma elapsed_meas (ha : ∀ t ≥ 0, Measurable[ℱ t] (X t))
    (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (ht : 0 ≤ t) :
    Measurable[ℱ t] (fun w => elapsed X w t) := by
  have hm := joint_past ha hc ht
  let _ := ℱ t
  have he : (fun w => elapsed X w t) =
      fun w => t + ∫ r, mass (X (max (min r t) 0) w) ∂spanTime t := by
    ext w
    refine congrArg (t+·) (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_)
    rw [min_eq_left hr.2,max_eq_left hr.1.le]
  rw [he]
  exact measurable_const.add (param_integral (Cut.mass_meas.comp hm))

lemma localize (P : Measure Ω) (ha : ∀ t ≥ 0, Measurable[ℱ t] (X t))
    (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) : ∃ τ, Localization P ℱ X τ := by
  choose τ hb he using elapsed_reaches hc
  refine ⟨τ,fun n t => ?_,hb,?_,ae_of_all _ fun w => ?_,fun n => ae_of_all _ fun w => ?_⟩
  · by_cases ht : 0 ≤ t
    · have hh : {w | (τ n w : WithTop ℝ) ≤ ↑t} = {w | (n:ℝ) ≤ elapsed X w t} := by
        ext w
        simp only [mem_ofPred_eq,WithTop.coe_le_coe]
        rw [← (elapsed_mono hc w).le_iff_le (hb n w).1 ht,he]
      rw [hh]
      have hm := elapsed_meas ha hc ht
      let _ := ℱ t
      exact measurableSet_le measurable_const hm
    · have hh : {w | (τ n w : WithTop ℝ) ≤ ↑t} = ∅ := eq_empty_of_forall_notMem fun w hw =>
        ht ((hb n w).1.trans (WithTop.coe_le_coe.mp hw))
      rw [hh]; exact @MeasurableSet.empty Ω (ℱ t)
  · intro w i j hij
    rw [← (elapsed_mono hc w).le_iff_le (hb i w).1 (hb j w).1,he,he]
    exact_mod_cast hij
  · refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (elapsed X w (max t 0)))] with n hn
    apply (le_max_left t 0).trans
    rw [← (elapsed_mono hc w).le_iff_le (le_max_right t 0) (hb n w).1,he]
    exact hn
  · exact (le_add_of_nonneg_left (hb n w).1).trans_eq (he n w)

end StableHeat.Joint

