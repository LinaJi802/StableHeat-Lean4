import checks.PriorCharge

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The cutoff χ of Step 4. The primitive of 1+J is strictly
increasing, so the corner of the positive part affects a null set. -/
variable {j : ℝ → ℝ}

def debit (s : ℝ) (j : ℝ → ℝ) (v : ℝ) := ∫ t in Ioc s v, consume j t
def room (K s : ℝ) (j : ℝ → ℝ) (v : ℝ) := 1 - debit s j v / K
def chi (K s : ℝ) (j : ℝ → ℝ) (v : ℝ) := max 0 (room K s j v)
def chiRate (K s : ℝ) (j : ℝ → ℝ) (v : ℝ) :=
  if 0 < room K s j v then -(consume j v / K) else 0

lemma debit_strict (hst : s ≤ t) (hi : IntegrableOn j (Ioc s t))
    (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) :
    StrictMonoOn (debit s j) (Icc s t) := by
  have hd : Scalar s t (debit s j) (consume j) := Scalar.primitive (consumed_int hi) hst
  intro x hx y hy hxy
  have h := hd.on hx.1 hxy.le hy.2
  have hs := Ioc_subset_Ioc hx.1 hy.2
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioc x y) := integrableOn_const (by simp)
  have he : (∫ _ in Ioc x y, (1:ℝ)) ≤ ∫ v in Ioc x y, consume j v :=
    integral_mono_ae h₁ (h.int hxy.le)
      ((hn.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))).mono
        fun _ hv => le_add_of_nonneg_right hv)
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one,
    max_eq_left (sub_nonneg.mpr hxy.le),h.integral hxy.le] at he
  exact sub_pos.mp ((sub_pos.mpr hxy).trans_le he)

lemma room_ae (hK : 0 < k) (hst : s ≤ t) (hi : IntegrableOn j (Ioc s t))
    (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) :
    ∀ᵐ v ∂volume.restrict (Ioo s t), room k s j v ≠ 0 := by
  let E := {v | v ∈ Ioo s t ∧ room k s j v = 0}
  have hm : E.Subsingleton := by
    intro x hx y hy
    have hf v (hv : v ∈ E) : debit s j v = k := by
      have he := sub_eq_zero.mp hv.2
      simpa only [one_mul] using (div_eq_iff hK.ne').mp he.symm
    exact (debit_strict hst hi hn).injOn (Ioo_subset_Icc_self hx.1)
      (Ioo_subset_Icc_self hy.1) ((hf x hx).trans (hf y hy).symm)
  rw [ae_restrict_iff' measurableSet_Ioo,ae_iff]
  refine measure_mono_null ?_ (hm.measure_zero volume)
  intro v hv
  exact ⟨(not_imp.mp hv).1,not_not.mp (not_imp.mp hv).2⟩

lemma chi_start (k s j) : chi k s j s = 1 := by simp [chi,room,debit]

lemma chi_range (hk : 0 < k) (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) :
    chi k s j t ∈ Icc 0 1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ ?_)⟩
  exact div_nonneg (integral_nonneg_of_ae (hn.mono fun _ h => add_nonneg zero_le_one h)) hk.le

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.debit_strict
#print axioms StableHeat.Growth.Sampling.room_ae
#print axioms StableHeat.Growth.Sampling.chi_range

