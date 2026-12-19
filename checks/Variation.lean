import checks.Strength

/-! The derivative from (3.7) has heat-kernel initial trace, satisfies
the linearized mild equation all the way to zero and has the killed
evolution on every positive compact time interval. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

open SPDE

def rateAt (a L : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  a * Y a L f t x ^ (a-1)

def variation (a L : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  -(rateAt a L f t x * B a L f t x)

namespace Input
variable (H : Input a L f)
include H

lemma diff_mesh (t x : ℝ) :
    Tendsto (fun n => diff a L (mesh n) f t x) atTop (𝓝 (B a L f t x)) := by
  by_cases ht : 0 < t
  · exact (H.diff_tendsto ht x).comp mesh_limit
  have e (d : ℝ) (hd : 0 < d) : diff a L d f t x = K 0 x := by
    simp only [diff,Y,V,ht,ite_false,input]
    field_simp
    ring
  have he : {v | ∃ d > 0, diff a L d f t x = v} = {K 0 x} := by
    ext v
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact e d hd
    · rintro (rfl : v = K 0 x)
      exact ⟨1,one_pos,e 1 one_pos⟩
  rw [B,he,csSup_singleton]
  exact tendsto_const_nhds.congr' (.of_forall fun n => (e _ (mesh_pos n)).symm)

lemma B_meas : Measurable (Function.uncurry (B a L f)) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n => Function.uncurry (diff a L (mesh n) f)) ?_
    (tendsto_pi_nhds.mpr (fun p => H.diff_mesh p.1 p.2))
  exact fun n => measurable_const.mul (((H.bump (mesh_pos n).le).mild.meas).sub H.mild.meas)

lemma B_within : Within K (B a L f) :=
  ⟨H.B_meas,fun _ ht x => (H.B_bounds ht x).1,fun _ ht x => (H.B_bounds ht x).2⟩

lemma rateAt_control : ∃ c ≥ 0, Control (variation a L f) K (k c) := by
  obtain ⟨c,hc⟩ := exists_cap H.ha H.raw
  refine ⟨c,hc.pos,⟨((measurable_const.mul
    (H.mild.meas.pow_const (a-1))).mul H.B_meas).neg,?_⟩⟩
  intro s hs x
  have hb := H.B_bounds hs x
  have hn : 0 ≤ rateAt a L f s x :=
    mul_nonneg (zero_lt_one.trans H.ha.1).le (rpow_nonneg (H.nn hs x) _)
  rw [variation,abs_neg,abs_of_nonneg (mul_nonneg hn hb.1)]
  exact mul_le_mul (hc.rate H.mild.within hs x) hb.2 hb.1 ((k_rate hc.pos).nn _ hs)

lemma variation_limit (ht : 0 < t) (x) :
    Tendsto (fun n => change a L (mesh n) f t x) atTop (𝓝 (variation a L f t x)) := by
  have h : Tendsto (fun n => Y a (L+mesh n) f t x) atTop (𝓝 (Y a L f t x)) := by
    have hu := (mesh_limit.mono_right nhdsWithin_le_nhds).mul_const (Form.Z/√t)
    rw [zero_mul] at hu
    have he := hu.add_const (Y a L f t x)
    rw [zero_add] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => H.up (mesh_pos n).le ht x) (fun n => sub_le_iff_le_add.mp
        (H.increment_bound (mesh_pos n) ht x))
  have he : Tendsto (fun n => θrate a L (mesh n) f t x) atTop (𝓝 (rateAt a L f t x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h.rpow_const (Or.inr (sub_nonneg.mpr H.ha.1.le))).const_mul a)
      (fun n => (slope_bounds H.ha (H.nn ht x) (H.up (mesh_pos n).le ht x)).1)
      (fun n => (slope_bounds H.ha (H.nn ht x) (H.up (mesh_pos n).le ht x)).2)
  exact (he.mul (H.diff_mesh t x)).neg.congr'
    (.of_forall fun n => (H.change_eq (mesh_pos n) ht x).symm)

theorem B_evolves : Evolves K (variation a L f) (B a L f) := by
  obtain ⟨c,hc,hb⟩ := H.cap zero_le_one
  have he (n) : Control (change a L (mesh n) f) K (k c) := by
    obtain ⟨_,_,hd⟩ := H.change_control (mesh_pos n)
    refine ⟨hd.meas,?_⟩
    intro r hr y
    have hh : mesh n ≤ 1 := (div_le_self zero_le_one (by simp) : 1/((n:ℝ)+1) ≤ 1)
    have hs := H.diff_bounds (mesh_pos n) hr y
    have h₁ := (slope_mono H.ha (H.nn hr y) ((H.bump (mesh_pos n).le).nn hr y) le_rfl
      ((H.bump (mesh_pos n).le).order_strength (add_le_add_right hh L) hr y)).trans (hb r hr y)
    rw [H.change_eq (mesh_pos n) hr y,abs_neg,
      abs_of_nonneg (mul_nonneg (H.rate_nn (mesh_pos n).le hr y) hs.1)]
    exact mul_le_mul h₁ hs.2 hs.1 ((k_rate hc).nn _ hr)
  intro t ht x
  have h := (J_tendsto Free.kernel (k_rate hc) he (fun _ hr => H.variation_limit hr) ht x).const_add
    (K t x)
  exact tendsto_nhds_unique (H.diff_mesh t x)
    (h.congr' (.of_forall fun n => (H.evolves (mesh_pos n) _ ht x).symm))

theorem B_trajectory : Trajectory (B a L f) (variation a L f) := by
  obtain ⟨c,hc,hF⟩ := H.rateAt_control
  have hk := k_rate hc
  have hQ := Free.kernel
  refine ⟨H.B_within.strip hQ,fun _ ht => hF.bb hQ ht,?_,?_⟩
  · intro s t hs hst x
    have hi := hF.back_interval hQ hk (hs.trans_le hst) x
    have hc : AbsolutelyContinuousOnInterval (fun _ => K t x) 0 t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have hp := hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
    apply (hp.mono (uIcc_subset_uIcc_right (mem_uIcc_of_le hs.le hst))).congr
    rw [uIcc_of_le hst]
    exact fun r hr => (H.B_evolves.transport hQ hF hk (hs.trans_le hr.1) hr.2 _).symm
  · intro s t hs hst x
    have hi := hF.back_interval hQ hk (hs.trans_le hst) x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr hd
    have hd' := (hd (mem_uIcc_of_le (hs.trans hr.1).le hr.2.le) 0 (by simp)).const_add (K t x)
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact H.B_evolves.transport hQ hF hk (hs.trans hz.1) hz.2.le _

theorem B_killed (hs : 0 < s) (hst : s ≤ t) :
    Killed s t (rateAt a L f) (B a L f) :=
  segment H.B_trajectory hs hst

end Input

#print axioms StableHeat.Mix.Input.B_evolves
#print axioms StableHeat.Mix.Input.B_killed

end StableHeat.Mix
