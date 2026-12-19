import checks.SummableJumps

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

theorem closed_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (he : 0 < ε) (ht : t ∈ Ico (0:ℝ) T) :
    (∫⁻ w, sumJumps E T x ε X Y (Ioc 0 t) w ∂P) ≤ ENNReal.ofReal (startPsi E T x ε μ η) := by
  have hi := (single_ray_total hx hy ha E x he ht).2
  have hj := (augmented_read hx hy ha E x he ht).2
  rw [← lintegral_congr_ae (closed_sum hx hy ha E x he ht),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    ← augmented_value hx hy ha E x he ht]
  exact ENNReal.ofReal_le_ofReal (integral_mono hi hj (fun _ =>
    le_add_of_nonneg_left (gross_nn _ _ _ _)))

lemma exhaust_marks (hT : 0 < T) :
    {p : Mark | p.1 ∈ Ioo (0:ℝ) T} = ⋃ n, markSpan 0 (theta T n) := by
  ext p
  rw [mem_iUnion]
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := ((theta_limit hT).eventually (le_mem_nhds hp.2)).exists
    exact ⟨n,hp.1,hn⟩
  rintro ⟨n,hn⟩
  exact ⟨hn.1,hn.2.trans_lt (theta_mem hT n).2⟩

theorem jump_sup (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hT : 0 < T) (he : 0 ≤ ε) :
    sumJumps E T x ε X Y (Ioo 0 T) =ᵐ[P]
      fun w => ⨆ n, receipts N (markedD E T x ε X Y u v) 0 (theta T n) w := by
  filter_upwards [all_times hx hy ha E x hT.le] with w h
  rw [← h ε he _ Subset.rfl,exhaust_marks hT]
  have hd : Monotone (fun n => markSpan 0 (theta T n)) :=
    fun _ _ hn _ hp => Ioc_subset_Ioc_right (theta_mono T hn) hp
  exact setLIntegral_iUnion_of_directed _ hd.directed_le

theorem jump_measurable (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hT : 0 < T) (he : 0 ≤ ε) :
    AEMeasurable (sumJumps E T x ε X Y (Ioo 0 T)) P :=
  (Measurable.iSup (fun n => (receipts_meas N
    (markedD_meas hx hy ha E T x ε) (theta T n)).mono (ℱ.le _) le_rfl)).aemeasurable.congr
    (jump_sup hx hy ha E x hT he).symm

theorem open_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hT : 0 < T) (he : 0 < ε) :
    (∫⁻ w, sumJumps E T x ε X Y (Ioo 0 T) w ∂P) ≤ ENNReal.ofReal (startPsi E T x ε μ η) := by
  rw [lintegral_congr_ae (jump_sup hx hy ha E x hT he.le)]
  rw [lintegral_iSup _ (fun _ _ hn w => lintegral_mono_set
    (show markSpan 0 (theta T _) ⊆ markSpan 0 (theta T _) from
      fun _ hp => Ioc_subset_Ioc_right (theta_mono T hn) hp))]
  · refine iSup_le fun n => ?_
    have ht := theta_mem hT n
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (closed_bound hx hy ha E x he ht)
    filter_upwards [all_times hx hy ha E x hT.le] with w hw
    exact hw ε he.le _ fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  exact fun n => (receipts_meas N (markedD_meas hx hy ha E T x ε) (theta T n)).mono
    (ℱ.le _) le_rfl

end Details

end Manuscript

#print axioms Manuscript.Details.closed_bound
#print axioms Manuscript.Details.exhaust_marks
#print axioms Manuscript.Details.jump_sup
#print axioms Manuscript.Details.jump_measurable
#print axioms Manuscript.Details.open_bound

