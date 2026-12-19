import StableHeat.Integrals.Defined

/-! The mass estimate immediately following Definition 1.1, simultaneously for all finite horizons. -/
noncomputable section
namespace StableHeat.HalfLine
open Real Set MeasureTheory ProbabilityTheory Filter Topology Function Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {φ : ℝ → ℝ} {T : ℝ≥0}

open Joint (strip spanTime)

def supNorm (φ : ℝ → ℝ) : ℝ := sSup (range fun x => |φ x|)
def pathMass (X : Process Ω) (w : Ω) (T : ℝ) :=
  (fun s : ℝ => mass (X s.toNNReal w)) '' Icc (0:ℝ) T

lemma supNorm_bound (hf : Test φ) (y) : |φ y| ≤ supNorm φ := by
  obtain ⟨C,hC⟩ := hf.smooth.bb.bound
  apply le_csSup _ (mem_range_self y)
  exact ⟨C,forall_mem_range.mpr hC⟩

theorem DensityPath.local_bound (h : DensityPath P 𝓖 μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Test φ) :
    ∀ᵐ w ∂P, ∀ T : ℝ, 0 ≤ T →
      BddAbove (pathMass X w T) ∧
      Integrable (fun z : ℝ × ℝ => |φ z.2| ^ a * u z.1.toNNReal w z.2) (strip T) ∧
      (∫ s in Ioc (0:ℝ) T, ∫ y, |φ y| ^ a * u s.toNNReal w y) ≤
        T * supNorm φ ^ a * sSup (pathMass X w T) := by
  have H := h.extend
  filter_upwards [H.cadlag,Measure.ae_ae_of_ae_prod H.represents] with w hc hd
  intro T ht
  have hb : BddAbove (pathMass X w T) := by
    obtain ⟨C,_,hC⟩ := Cad.mass (q := fun r : ℝ => X r.toNNReal w) hc (T := T)
    exact ⟨C,forall_mem_image.mpr hC⟩
  have hn : 0 ≤ sSup (pathMass X w T) :=
    (mass_nn _).trans (le_csSup hb (mem_image_of_mem _ (left_mem_Icc.mpr ht)))
  let B := supNorm φ ^ a
  have hB : 0 ≤ B := rpow_nonneg ((abs_nonneg _).trans (supNorm_bound hf 0)) _
  let f := fun z : ℝ × ℝ => |φ z.2| ^ a * u z.1.toNNReal w z.2
  have hm : Measurable f :=
    ((continuous_abs.measurable.comp (hf.meas.comp measurable_snd)).pow_const a).mul
      (H.predictable.section w)
  have h₀ (z) : 0 ≤ f z := mul_nonneg (rpow_nonneg (abs_nonneg _) _) (h.nonneg _ _ _)
  have hz : Budget (strip T) f ((spanTime T).real univ * (B * sSup (pathMass X w T))) := by
    apply Budget.uniform hm h₀ (mul_nonneg hB hn)
    filter_upwards [ae_mono (Measure.restrict_mono_set volume
      (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ hh => hh.1)) hd,
      ae_restrict_mem measurableSet_Ioc] with s hs hs'
    have hy : Represents (X s.toNNReal w) (u s.toNNReal w) :=
      ⟨H.predictable.space s w,h.nonneg _ _,hs⟩
    have hy' : Budget volume (u s.toNNReal w) (sSup (pathMass X w T)) :=
      ⟨ae_of_all _ hy.nn,hy.slice.int,hy.total.trans_le
        (le_csSup hb (mem_image_of_mem _ (Ioc_subset_Icc_self hs')))⟩
    refine (hy'.scale hB).mono (hm.comp measurable_prodMk_left)
      (ae_of_all _ fun _ => h₀ _) (ae_of_all _ fun y => ?_)
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (abs_nonneg _) (supNorm_bound hf y) (zero_le_one.trans ha.1.le)) (hy.nn y)
  refine ⟨hb,hz.int,?_⟩
  have hi := (integral_prod _ hz.int).symm.trans_le hz.le
  rw [measureReal_restrict_apply_univ,volume_real_Ioc_of_le ht,sub_zero,← mul_assoc] at hi
  exact hi

end StableHeat.HalfLine
