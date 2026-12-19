import StableHeat.Tight.Point

/-! Uniform modular estimates for bounded tests and heat kernels. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open Jump Poisson
variable {h ε C : ℝ} {F : ℝ → ℝ → ℝ}

lemma mark_toll (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ω F)
    {r : ℝ} (hr : r ∈ Ioc s t) (x) :
    Budget (nu a) (fun z => toll (reward a d μ s t F ω (r,x,z)))
      (|F r x|^a * density a d μ r ω x) := by
  have hu := density_nn a d μ r ω x
  have he := branch ha hd hu (abs_nonneg (F r x))
  have hj := (mean_real ha hd hu).1
  simp only [reward,ite_eq_left hr,size_J (zero_lt_one.trans ha.1) hd.le]
  refine ⟨ae_of_all _ fun _ => toll_nn _,toll_int (hj.mul_const _),?_⟩
  simp only [toll,abs_mul,abs_of_nonneg (J_nn _ _ _ _),mul_comm _ |F r x|]
  rw [he.1,mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp he.2.1) hu

lemma bounded_toll (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hm : Measurable (Function.uncurry F)) (hC : ∀ r x, |F r x| ≤ C) :
    Budget (coins a) (fun q => toll (reward a d μ s t F q.1 q.2)) ((t-s)*(C^a*mass μ)) := by
  have hc := (abs_nonneg _).trans (hC 0 0)
  refine uniform (H := fun ω p => toll (reward a d μ s t F ω p)) ha hd μ
    (toll_cont.measurable.comp (mreward a d μ s t hm)) (fun _ _ => toll_nn _) hs hst
    (fun ω p hp => by simp [reward,hp,toll]) (rpow_nonneg hc a) ?_
  intro r hr x ω
  exact (mark_toll ha hd μ ω F hr x).bigger (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (abs_nonneg _) (hC _ _) (zero_lt_one.trans ha.1).le) (density_nn _ _ _ _ _ _))

lemma reflected (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) (hh : 0 < h) :
    Budget (volume.restrict (Ioc s t)) (fun r => heatPow a (t-r+h)) ((t-s)^drain a/drain a) := by
  have hi := (((intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hst)).mpr
    (heatPow_int ha (sub_nonneg.mpr hst))).comp_sub_left t).symm
  rw [sub_zero,sub_sub_cancel] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi
  have he : (∫ r in Ioc s t, heatPow a (t-r)) = (t-s)^drain a/drain a := by
    rw [← intervalIntegral.integral_of_le hst,intervalIntegral.integral_comp_sub_left,sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hst),heatPow_total ha (sub_nonneg.mpr hst)]
  have hr : ∀ᵐ r ∂volume.restrict (Ioc s t), r < t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.2
  have hb : Budget (volume.restrict (Ioc s t)) (fun r => heatPow a (t-r))
      ((t-s)^drain a/drain a) :=
    ⟨hr.mono (fun _ h => (heatPow_pos a (sub_pos.mpr h)).le),hi',he.le⟩
  exact hb.mono (by unfold heatPow; fun_prop)
    (hr.mono fun _ h => (heatPow_pos a (add_pos (sub_pos.mpr h) hh)).le)
    (hr.mono fun _ h => rpow_le_rpow_of_nonpos (sub_pos.mpr h) (le_add_of_nonneg_right hh.le)
      (by linarith [ha.1] : (1-a)/2 ≤ 0))

lemma mheat_power (ha : 1 < a) (μ) (hs : 0 < s) (hh : 0 < h) (x) :
    Budget volume (fun y => heatTest h x y ^ a * M s y μ)
      (Both.cap a * heatPow a h * M (s+h) x μ) := by
  have hf := (Physical.state_slice hs μ).1
  have hi := weight_budget ha hh hf Slice.zero x
  unfold Jump.weight at hi
  simp only [add_zero,Bands.A,Bands.av,pair,zero_mul,integral_zero] at hi
  rw [Physical.M_av μ hs hh]
  exact hi

end StableHeat.Cut
