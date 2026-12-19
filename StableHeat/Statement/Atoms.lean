import StableHeat.Atoms.Identify
import StableHeat.Statement.Weak

/-! All jumps of a solution. The exceptional event is independent of
the time and of the noise atom. At each such time there is a single mark. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

def preState (X : Process Ω) (t : ℝ) (w : Ω) :=
  leftLim (fun r : ℝ => X r.toNNReal w) t

omit m in
lemma preState_eq (X : Process Ω) (t) (w) :
    preState X t w = Paper.prior (fun r => X r.toNNReal) w t := by
  have he (r : ℝ) : (max r 0).toNNReal = r.toNNReal := Real.toNNReal_coe (r := r.toNNReal)
  simp only [preState,Paper.prior,he]

theorem jumps (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P,
      (∀ t > 0, Tendsto (fun r : ℝ => X r.toNNReal w) (𝓝[<] t) (𝓝 (preState X t w))) ∧
      (∀ p : Mark, N.N w {p} ≠ 0 →
        N.N w {q | q.1 = p.1} = 1 ∧
        (X p.1.toNNReal w : Measure ℝ) = (preState X p.1 w : Measure ℝ) +
          ENNReal.ofReal (u p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2) • Measure.dirac p.2.1) ∧
      (∀ t > 0, (∀ p : Mark, p.1 = t → N.N w {p} = 0) → X t.toNNReal w = preState X t w) := by
  have h := ((weakEquation_iff ha).mp S).extend
  filter_upwards [h.at_atom ha,h.off_atoms ha,N.extend.toNoise.simple_marks,S.1.cadlag]
    with w hw ho hs hc
  refine ⟨fun t _ => (cadlag_up hc).tendsto_nhdsLT_leftLim t,?_,?_⟩
  · intro p hp
    refine ⟨(hs.atom hp).2.2,?_⟩
    have hh : X p.1.toNNReal w =
        Cut.place (preState X p.1 w) p.2.1 (u p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2) := by
      rw [preState_eq]
      exact hw _ hp
    rw [hh,Cut.place_raw]
  intro t ht he
  rw [preState_eq]
  exact ho t ht he

theorem no_mark_ae (N : Rain a P 𝓖) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ p : Mark, p.1 = t → N.N w {p} = 0 := by
  filter_upwards [N.extend.reads] with w hw
  have hν : SFinite (N.N w) := by
    change Cloud.N (N.extend.config w) = N.N w at hw
    rw [← hw]
    infer_instance
  have hc : {t : ℝ | 0 < N.N w {p | p.1 = t}}.Countable :=
    Measure.countable_meas_level_set_pos measurable_fst
  apply ae_restrict_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hc.measure_zero volume)] with t ht p hp
  have hs : N.N w {q | q.1 = t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
  exact measure_mono_null (singleton_subset_iff.mpr hp) hs

theorem pre_density (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (preState X t w : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (u t.toNNReal w y)) := by
  filter_upwards [jumps S ha,no_mark_ae N,Measure.ae_ae_of_ae_prod S.1.represents]
    with w hj hw he
  filter_upwards [hw,he,ae_restrict_mem measurableSet_Ioi] with t hm ht hp
  rw [← hj.2.2 t hp hm]
  exact ht

end StableHeat.Statement
