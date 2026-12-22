import Stable1222Step
import checks.StabilityOnChangingStrip

/-!
# Uniform delayed averaging with moving initial measures

For Proposition 3.1, lines 1721–1723, 1755–1761 and 1805–1808.
The cutoff fields are the regularizations constructed from the noise.
Weak convergence of the deterministic initial states suffices. The
positive cutoffs need not converge for this second replacement.
-/

noncomputable section
namespace Manuscript.Mesh
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
open StableHeat SPDE Counting Joint Poisson
universe u

variable {a T ε : ℝ} {μ : SPDE.State} {U : ℕ → SPDE.State} {D : ℕ → ℝ}

private lemma displacement_compare (l : ℕ) (X Y : Lone T) :
    displacement l X ≤ 2 * dist X Y + displacement l Y := by
  have ht := (dist_triangle (delayed l X) (delayed l Y) X).trans
    (add_le_add (delayed_contract l X Y) (dist_triangle _ Y _))
  rw [dist_comm Y X] at ht
  unfold displacement
  linarith only [ht]

private lemma field_dist_meas {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Lone T}
    (hx : Measurable X) (hy : Measurable Y) : Measurable (fun w => dist (X w) (Y w)) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact hx.dist hy

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m}

/-- Transport the common-noise estimate from the canonical Poisson law. -/
theorem step3_field_distance (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : ∀ n, 0 < D n) (hU : Tendsto U atTop (𝓝 μ)) (T : ℝ) :
    Tendsto (fun n => ∫ w, dist (sampleField R (U n) T (D n) w)
      (sampleField R μ T (D n) w) ∂P) atTop (𝓝 0) := by
  refine (Joint.spacetime_stability ha hd hU T).congr' (Eventually.of_forall fun n => ?_)
  let g := fun w : Cloud.World => dist
    (pack T (Joint.panel (Cut.density a (D n) (U n)) w))
    (pack T (Joint.panel (Cut.density a (D n) μ) w))
  have hm : Measurable g := field_dist_meas
    (pack_meas T (Joint.mpanel (Cut.predictable a (D n) (U n))))
    (pack_meas T (Joint.mpanel (Cut.predictable a (D n) μ)))
  have hg : (∫ w, g (R.config w) ∂P) = ∫ w, g w ∂Cloud.base a := by
    rw [← integral_map R.config_law.measurable.aemeasurable hm.aestronglyMeasurable,
      R.config_law.map_eq]
  refine Eq.trans ?_ hg.symm
  apply integral_congr_ae
  filter_upwards [(Joint.cut_panel ha (hd n) (U n) T).int.prod_left_ae,
    (Joint.cut_panel ha (hd n) μ T).int.prod_left_ae] with w hx hy
  exact (pack_dist hx hy).symm

/-- A finite initial segment uses the fixed-state estimate individually.
The tail is compared to the regularizations at the limiting state. -/
theorem step3_displacement (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : ∀ n, 0 < D n) (hU : Tendsto U atTop (𝓝 μ)) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ n,
      Budget P (fun w => displacement l (sampleField R (U n) T (D n) w)) ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((step3_field_distance R ha hd hU T).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity)))
  have hfin : ∀ᶠ l in atTop, ∀ i ∈ Iio N,
      Budget P (fun w => displacement l (sampleField R (U i) T (D i) w)) ε :=
    (eventually_all_finite (finite_Iio N)).mpr fun i _ =>
      (uniform_displacement R ha (U i) hT hε).mono fun _ hl => hl _ (hd i)
  filter_upwards [hfin,uniform_displacement R ha μ hT (half_pos hε)] with l hf hl n
  rcases lt_or_ge n N with hn|hn
  · exact hf n hn
  have hb : Budget P (fun w => dist (sampleField R (U n) T (D n) w)
      (sampleField R μ T (D n) w)) (ε/4) := by
    have hi := ((sample_mass R ha (hd n) (U n) hT).add (sample_mass R ha (hd n) μ hT)).mono
      (field_dist_meas (sampleField_meas R (U n) T (D n)) (sampleField_meas R μ T (D n)))
      (ae_of_all _ fun _ => dist_nonneg)
      (ae_of_all _ fun _ => by
        dsimp only
        rw [dist_eq_norm]
        exact norm_sub_le _ _)
    exact ⟨hi.nn,hi.int,(hN n hn).le⟩
  have he := ((hb.scale (by norm_num : (0:ℝ) ≤ 2)).add (hl _ (hd n))).bigger
    (show 2*(ε/4) + ε/2 ≤ ε by linarith)
  exact he.mono ((displacement_meas T l).comp (sampleField_meas R (U n) T (D n)))
    (ae_of_all _ fun _ => dist_nonneg) (ae_of_all _ fun _ => displacement_compare l _ _)

private lemma change_rain {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {𝓖 : Filtration ℝ m'} (R : Rain a P ℱ) (S : Rain a Q 𝓖)
    {d : ℝ} {l : ℕ}
    (h : Budget P (fun w => displacement l (sampleField R μ T d w)) ε) :
    Budget Q (fun w => displacement l (sampleField S μ T d w)) ε := by
  let g := fun w : Cloud.World => displacement l (pack T (Joint.panel (Cut.density a d μ) w))
  have hm : Measurable g :=
    (displacement_meas T l).comp (pack_meas T (Joint.mpanel (Cut.predictable a d μ)))
  refine Budget.of_cap ((displacement_meas T l).comp (sampleField_meas S μ T d))
    (ae_of_all _ fun _ => dist_nonneg) h.pos ?_
  exact (S.config_law.lintegral_comp hm.ennreal_ofReal).trans_le
    ((R.config_law.lintegral_comp hm.ennreal_ofReal).symm.trans_le h.cap)

/-- Existence of both versions compared by the uniform bound below. -/
theorem step3_history_paths (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    {d : ℝ} (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T)
    {φ : ℝ → ℝ} (hφ : Replacement.StepTest φ) :
    ∃ I : ℝ → Ω → ℝ, ∃ J : ℕ → ℝ → Ω → ℝ,
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T I ∧
      ∀ l, IntegralOn R.toNoise
        (tested a φ (historyAverage l (sampleField R μ T d))) T (J l) := by
  obtain ⟨hm,hb⟩ := Replacement.step3_test hφ
  have hu := reading_sample R ha hd μ T
  have he := sample_mass R ha hd μ hT
  obtain ⟨I,hi⟩ := (two_processes R.toNoise ha hT hm hb hu he).1
  choose J hj using delayed_process R.toNoise ha hT hm hb (past_sample R ha hd μ T)
    (sampleField_meas R μ T d) hu.pos he.int
  exact ⟨I,J,hi,hj⟩

end

/-- Uniformity in the sequence index for the second stochastic replacement.
Only the two integrals at the same index must have common noise. -/
theorem step3_uniform_varying
    {Ω : ℕ → Type u} [m : ∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : ∀ i, Filtration ℝ (m i)}
    (R : ∀ i, Rain a (P i) (ℱ i)) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : ∀ n, 0 < D n) (hU : Tendsto U atTop (𝓝 μ)) (hT : 0 ≤ T)
    {φ : ℝ → ℝ} (hφ : Replacement.StepTest φ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ n, ∀ I J,
      IntegralOn (R n).toNoise (tested a φ ((R n).field (D n) (U n))) T I →
      IntegralOn (R n).toNoise
        (tested a φ (historyAverage l (sampleField (R n) (U n) T (D n)))) T J →
      Budget (P n) (peak (I-J) T) ε := by
  obtain ⟨hm,hb⟩ := Replacement.step3_test hφ
  have h₀ := zero_lt_one.trans ha.1
  have h := (tendsto_id (α := ℝ) (x := 𝓝 0) |>.rpow_const_nhds_zero
    (by positivity : 0 < 1/a)).const_mul (weakFactor a * Replacement.size φ)
  rw [mul_zero] at h
  obtain ⟨δ,hδ,hδ'⟩ := (((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually
      (gt_mem_nhds hε)))).exists
  filter_upwards [step3_displacement (R 0) ha hd hU hT hδ] with l hl n I J hi hj
  have hu := reading_sample (R n) ha (hd n) (U n) T
  have hp := past_sample (R n) ha (hd n) (U n) T
  have he : Budget (P n) (fun w => ‖sampleField (R n) (U n) T (D n) w -
      delayed l (sampleField (R n) (U n) T (D n) w)‖) δ := by
    apply (change_rain (R 0) (R n) (hl n)).transfer
    filter_upwards with w
    simp only [displacement,dist_comm _ (sampleField (R n) (U n) T (D n) w),dist_eq_norm]
  exact (second_replacement ha hT hm hb hu (reading_average hp hu.pos l) hi hj he).bigger hδ'.le

end Manuscript.Mesh

#print axioms Manuscript.Mesh.step3_field_distance
#print axioms Manuscript.Mesh.step3_displacement
#print axioms Manuscript.Mesh.step3_history_paths
#print axioms Manuscript.Mesh.step3_uniform_varying
