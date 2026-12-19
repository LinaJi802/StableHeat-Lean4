import checks.UnshiftedCharge

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid

theorem compensation_closed (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (T x : ℝ) (ht : 0 ≤ t) :
    (∫⁻ s in Ioc 0 t, average P E u v x s (T-s)) =
      2 * ∫⁻ w, receipts N (markedD E T x 0 X Y u v) 0 t w ∂P := by
  have hm := markedD_meas hx hy ha E T x 0
  have he := interval_balance (first_balance N ht) le_rfl le_rfl hm.ofReal
  simp only [Pi.one_apply,one_mul] at he
  unfold receipts
  rw [clock_charge hx hy ha E T x ht,he,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  simp

lemma exhaust_times (hT : 0 < T) :
    Ioo (0:ℝ) T = ⋃ n, Ioc 0 (theta T n) := by
  ext r
  rw [mem_iUnion]
  constructor
  · intro hr
    obtain ⟨n,hn⟩ := ((theta_limit hT).eventually (le_mem_nhds hr.2)).exists
    exact ⟨n,hr.1,hn⟩
  rintro ⟨n,hn⟩
  exact ⟨hn.1,hn.2.trans_lt (theta_mem hT n).2⟩

theorem ray_compensation (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    (∫⁻ s in Ioc 0 T, average P E u v x s (T-s)) = 2 * expectedJumps P E T x X Y 0 := by
  have ht : Monotone (fun n => Ioc 0 (theta T n)) :=
    fun _ _ hn => Ioc_subset_Ioc_right (theta_mono T hn)
  have hm (n) : Measurable (receipts N (markedD E T x 0 X Y u v) 0 (theta T n)) :=
    (receipts_meas N (markedD_meas hx hy ha E T x 0) (theta T n)).mono (ℱ.le _) le_rfl
  have hh : Monotone (fun n => receipts N (markedD E T x 0 X Y u v) 0 (theta T n)) :=
    fun _ _ hn _ => lintegral_mono_set fun _ hp => ht hn hp
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,exhaust_times hT,
    setLIntegral_iUnion_of_directed _ ht.directed_le,expectedJumps,
    lintegral_congr_ae (jump_sup hx hy ha E x hT le_rfl),lintegral_iSup hm hh,
    ENNReal.mul_iSup]
  exact iSup_congr fun n => compensation_closed hx hy ha E T x (theta_mem hT n).1

theorem sharpened_ray (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    (∫⁻ s in Ioc 0 T, average P E u v x s (T-s)) ≤
      2 * ENNReal.ofReal (√(rayStart E T x μ * rayStart E T x η)) := by
  rw [ray_compensation hx hy ha E x hT]
  exact mul_le_mul' le_rfl (zero_bound hx hy ha E x hT)

end Details

end Manuscript

#print axioms Manuscript.Details.compensation_closed
#print axioms Manuscript.Details.ray_compensation
#print axioms Manuscript.Details.sharpened_ray

