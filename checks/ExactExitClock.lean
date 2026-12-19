import checks.OptionalWeights
import checks.ChangedLaw

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


def exitWeight (h s t : ℝ) := (t+h-s)^(-(1/4):ℝ)

omit m in
lemma mass_first {D : ℝ → Ω → ℝ} (w : Ω) (ht : t ∈ Icc (0:ℝ) 1) (b : ℝ) :
    firstMass t b (fun s => D s w) ≤ clipped D b w := by
  rw [← WithTop.coe_le_coe,clipped_val]
  have he := mass_le_hit (c := b) (M := fun s => D s w) ht.1 (Or.inl rfl)
  refine le_min (Manuscript.Details.inf_lower ?_) (WithTop.coe_le_coe.mpr (he.trans ht.2))
  rintro _ ⟨s,rfl,hs,hb⟩
  exact WithTop.coe_le_coe.mpr (mass_le_hit ht.1 (Or.inr ⟨hs.1,hb⟩))

lemma weight_bound (ht : t ∈ Icc (1/2:ℝ) 1) (hh : h ∈ Ioo (0:ℝ) (1/4)) (hs : s ≤ t) :
    exp (readTime h t s / 4) ≤ 2 * exitWeight h s t := by
  have hu : 0 < t+h := by linarith [ht.1,hh.1]
  have hr : 0 < t+h-s := by linarith [hh.1]
  have h₁ := (log_le_sub_one_of_pos hu).trans (by linarith [ht.2,hh.2] : t+h-1 ≤ 1)
  have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h₂
  rw [readTime,exitWeight,← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_div hu.ne' hr.ne',log_mul (by norm_num) (rpow_pos_of_pos hr _).ne',log_rpow hr]
  linarith only [h₁,h₂]

omit m in
lemma clock_weight {D : ℝ → Ω → ℝ} (w : Ω) (ht : t ∈ Icc (1/2:ℝ) 1)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) (hs : clipped D b w ≤ t) :
    exp (massClock h t b (fun s => D s w) / 4) ≤ 2 * exitWeight h (clipped D b w) t := by
  have ht' : 0 ≤ t := by linarith [ht.1]
  exact (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (time_mono hh.1 ht' (mass_first w ⟨ht',ht.2⟩ b) hs) (by norm_num : (0:ℝ) ≤ 4))).trans
    (weight_bound ht hh hs)

omit m in
theorem Live.exact_weight {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
    (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hR : (record X Y u u' a z h Z b₀).Regular (ell h))
    (hs : clipped (capital X Y) (exp (√(ell h))*z) b₀.2 ≤ b₀.1.1) :
    stoppedDensity X Y u u' a z h Z b₀ ≤
      ENNReal.ofReal (2 * exitWeight h (clipped (capital X Y) (exp (√(ell h))*z) b₀.2) b₀.1.1) := by
  have hu := hR.path.gstops
  apply ENNReal.ofReal_le_ofReal
  exact (hu.2.2.1 _ ⟨hu.1.1,le_rfl⟩).2.trans
    ((exp_le_exp.mpr (div_le_div_of_nonneg_right hu.1.2 (by norm_num : (0:ℝ) ≤ 4))).trans
      (clock_weight _ L.inRect.1 hw.step hs))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.mass_first
#print axioms StableHeat.Growth.Sampling.weight_bound
#print axioms StableHeat.Growth.Sampling.clock_weight
#print axioms StableHeat.Growth.Sampling.Live.exact_weight

