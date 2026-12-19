import StableHeat.Statement.Law
import StableHeat.Joint.Probe
import StableHeat.Forecast.Right

/-! Recover the density in L¹ by one measurable function of the
measure-valued path. The map uses only rational times. In particular
it does not depend on a choice of construction of the solution. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}

open Joint (pack strip Lone)
open scoped StableHeat.Joint

def readDensity (v : SPDE.Sample) (z : ℝ × ℝ) : ℝ :=
  liminf (fun n => liminf (fun j =>
    M (mesh n) z.2 (v (Joint.Round.nextTime j z.1).toNNReal)) atTop) atTop

def readL1 (T : ℝ) (v : SPDE.Sample) := pack T (readDensity v)

lemma readDensity_meas : Measurable (uncurry readDensity) := by
  refine Measurable.liminf (fun n => Measurable.liminf (fun j => ?_))
  have hm : Measurable (fun p : SPDE.Sample × ℝ × ℝ =>
      p.1 (Joint.Round.nextTime j p.2.1).toNNReal) := by
    refine Joint.Round.sample (Y := fun i (p : SPDE.Sample × ℝ × ℝ) => p.1 (Joint.Round.q i).toNNReal)
      ((Joint.Round.midx j).comp measurable_snd.fst) (fun i => ?_)
    exact (measurable_pi_apply _).comp measurable_fst
  exact Physical.mM hm measurable_const measurable_snd.snd

theorem readL1_meas (T : ℝ) : Measurable (readL1 T) := Joint.pack_meas T readDensity_meas

theorem readDensity_eq {v : SPDE.Sample} (hc : IsCadlag v) (z : ℝ × ℝ) :
    readDensity v z =
      liminf (fun n => M (mesh n) z.2 (v z.1.toNNReal)) atTop := by
  have he (n : ℕ) : Tendsto
      (fun j => M (mesh n) z.2 (v (Joint.Round.nextTime j z.1).toNNReal)) atTop
      (𝓝 (M (mesh n) z.2 (v z.1.toNNReal))) :=
    ((Joint.M_cont (mesh_pos n) _).tendsto _).comp
      (((cadlag_up hc).isRightContinuous _).tendsto.comp (Joint.Round.limit _))
  simp only [readDensity,(he _).liminf_eq]

lemma readDensity_slice {v : SPDE.Sample} (hc : IsCadlag v)
    {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) {s : ℝ}
    (hs : (v s.toNNReal : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (f y)) :
    ∀ᵐ x ∂volume, readDensity v (s,x) = f x := by
  have hi := density_int (μ := v s.toNNReal) hm hn hs
  filter_upwards [Heat.ae_P_limit hi hm] with x hx
  rw [readDensity_eq hc]
  simp only [M_density (μ := v s.toNNReal) hm hn hs (mesh_pos _)]
  exact (hx.comp mesh_limit).liminf_eq

theorem readDensity_agrees (h : DensityPath P 𝓖 μ X u) :
    ∀ᵐ w ∂P, readDensity (fun t => X t w) =ᵐ[spacetime] densityOn u w := by
  filter_upwards [h.cadlag,Measure.ae_ae_of_ae_prod h.represents] with w hc hw
  have hm : Measurable (densityOn u w) :=
    (Joint.mpanel h.extend.predictable).comp (f := fun z : ℝ × ℝ => (w,z))
      (measurable_const.prodMk measurable_id')
  have hm' : Measurable (readDensity (fun t => X t w)) :=
    readDensity_meas.comp (f := fun z : ℝ × ℝ => ((fun t => X t w),z))
      (measurable_const.prodMk measurable_id')
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm' hm)).mpr ?_
  filter_upwards [hw] with s hs
  exact readDensity_slice (v := fun t => X t w) (s := s) (f := u s.toNNReal w)
    hc (h.extend.predictable.space s w) (h.nonneg s.toNNReal w) hs

theorem densityL1_read (h : DensityPath P 𝓖 μ X u) (T : ℝ) :
    densityL1 u T =ᵐ[P] readL1 T ∘ (fun w t => X t w) := by
  have hl : strip T ≤ spacetime :=
    Measure.prod_mono (Measure.restrict_mono_set _ Ioc_subset_Ioi_self) le_rfl
  filter_upwards [readDensity_agrees h,representsL1 h T] with w he hi
  have he' := he.filter_mono (ae_mono hl)
  exact Lp.ext (hi.2.trans (he'.symm.trans (Joint.pack_coe (hi.1.congr he'.symm)).symm))

end StableHeat.Statement
