import checks.UniformTightness
import checks.UniformMassTail

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable [IsProbabilityMeasure P]

omit m in
lemma mass_le_peak {X : SPDE.Path Ω} {w : Ω} (hc : IsCadlag (fun s => X (max s 0) w))
    (ht : t ∈ Icc 0 T) : mass (X t w) ≤ maxMass X T w := by
  have hi := hc.continuous_comp mass_cont
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hi
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  refine le_csSup ⟨C,?_⟩ ⟨t,ht,rfl⟩
  rintro _ ⟨r,hr,rfl⟩
  exact (le_abs_self _).trans (by
    simpa only [max_eq_left hr.1,Real.norm_eq_abs,comp_apply] using hC _ ⟨r,hr,rfl⟩)

lemma norm_le_mass (hf : Budget (strip T) f C) : ‖pack T f‖ ≤ C := by
  rw [L1.norm_eq_integral_norm]
  refine le_trans (integral_congr_ae ?_).le hf.le
  filter_upwards [pack_coe hf.int,hf.nn] with z hz hn
  exact (congrArg norm hz).trans (Real.norm_of_nonneg hn)

theorem sample_le_peak (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ‖sampleField R μ T d w‖ ≤
      (T+1) * maxMass (R.path d μ) T w := by
  have h := R.regular ha hd μ
  filter_upwards [(h.toProcess.restrict T).panel_mass,h.cadlag] with w hw hc
  refine (norm_le_mass (hw T le_rfl)).trans ?_
  have hm := (mass_nn _).trans (mass_le_peak hc (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩))
  refine (integral_mono_ae (along_mass hc le_rfl T)
    (integrable_const (maxMass (R.path d μ) T w))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => mass_le_peak hc (Ioc_subset_Icc_self ht))).trans ?_
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.mass_le_peak
#print axioms Manuscript.Mesh.norm_le_mass
#print axioms Manuscript.Mesh.sample_le_peak

