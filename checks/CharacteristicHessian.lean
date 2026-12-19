import checks.LawByHessian
import StableHeat.Physical.Characteristic

/-! Two-solution characteristic identity via the C² estimate. -/
noncomputable section

namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {a h s t r : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma full_law_hessian (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) :
    (stream P a s t h x X Y u v).Law (shifted q 0) := by
  have hf b := Ito.family (side_flow b hh x) t
  have hi (r) (hr : 0 ≤ r) :
      Integrable (fun ω => total (Ito.endpoint (branch false t h x)
        (branch true t h x) X Y r ω)) P := by
    simp only [ends,total,probe,Bool.false_eq_true,ite_false,ite_true]
    exact (heat_budget hx (lag_pos hh t r) hr x).int.add
      (heat_budget hy (lag_pos hh t r) hr x).int
  have hv : Aligned (stream P a s t h x X Y u v) :=
    ⟨Ito.valid hx hy ha (hf false) (hf true) hs t,ae_of_all _ (no_drift u v t),hi s hs,
      hi t (hs.trans ht),fun _ hF => Ito.mild hx hy ha (side_flow false hh x)
        (side_flow true hh x) hs ht le_rfl hF⟩
  refine remove_hessian q hv ?_ (no_jump hx hy (zero_lt_one.trans ha.1) hs hh t x)
  simp only [stream,Ito.sample,major,obs_total,jump_total]
  exact fees_int q hx hy ha hs hh t x

lemma carry_eq_hessian (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) :
    Integrable (carried q a t h x u v) (Ito.marks P a s t) ∧
    reward q P X Y t h x - reward q P X Y s (t+h-s) x =
      ∫ p, carried q a t h x u v p ∂Ito.marks P a s t := by
  have hL := full_law_hessian q hx hy ha hs ht hh x
  have he := hL.identity
  have hi := hL.jumps
  simp only [stream,Ito.sample,shifted_charge] at hi he
  refine ⟨hi,?_⟩
  simp only [ends,lag_end,no_drift,shifted_dir,Pi.zero_apply,sub_self,add_zero,Tune.grad,
    mul_zero,integral_zero,zero_add] at he
  simpa only [reward,endpoint,probe,amount,Bool.false_eq_true,ite_false,ite_true,shifted_val,
    add_zero,lag_eq ht] using he

theorem characteristic_hessian (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) :
    IntegrableOn (fun r => rate q P a u v r (t+h-r) x) (Ioc s t) ∧
    reward q P X Y t h x - reward q P X Y s (t+h-s) x =
      ∫ r in Ioc s t, rate q P a u v r (t+h-r) x := by
  obtain ⟨hi,he⟩ := carry_eq_hessian q hx hy ha hs ht hh x
  rw [Ito.marks] at hi he
  have hj := hi.integral_prod_left
  rw [clock] at hj
  rw [integral_prod _ hi,clock,integral_prod_symm _ hj] at he
  have hu : (fun r => ∫ ω, ∫ p, carried q a t h x u v ((ω,r),p) ∂Geometric.spatial a ∂P)
      =ᵐ[volume.restrict (Ioc s t)] fun r => rate q P a u v r (t+h-r) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [carried,lag_eq hr.2]; rfl
  exact ⟨hj.integral_prod_right.congr hu,he.trans (integral_congr_ae hu)⟩

end StableHeat.Physical

#print axioms StableHeat.Physical.full_law_hessian
#print axioms StableHeat.Physical.carry_eq_hessian
#print axioms StableHeat.Physical.characteristic_hessian

