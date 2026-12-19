import StableHeat.Ito.Mild
import StableHeat.Poisson.Adapted

/-! Passage to an integrated drift identity, with all limits in L¹. -/
noncomputable section
namespace StableHeat.SPDE.Mesh
open Set MeasureTheory Filter Topology Real Poisson Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t T K : ℝ} {y d : Ω → ℝ → ℝ}

namespace Rule
variable {A : Set Ω}

lemma first_on (h : Rule P ℱ T K y d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => approx (y ω) (d ω) 0 T s t) (P.restrict A) ∧
    (∫ ω, approx (y ω) (d ω) 0 T s t ∂P.restrict A) =
      (∫ ω, y ω t ∂P.restrict A) - (∫ ω, y ω s ∂P.restrict A) := by
  obtain ⟨Z,hZ,he⟩ := h.step _ hs _ hst ht
  have h₁ := h.adapted _ ⟨hs,hst.trans ht⟩
  have h₂ := h.adapted _ ⟨hs.trans hst,ht⟩
  have hi : Integrable (fun ω => y ω t) P := .of_bound
    (h₂.mono (ℱ.le _) le_rfl).aestronglyMeasurable 1 (h.factor.mono fun ω hw => by
      rw [Real.norm_eq_abs]; exact hw.unit _ ⟨hs.trans hst,ht⟩)
  have hj : Integrable (fun ω => y ω s * Z ω) P := by
    refine hZ.integrable.mono' (((h₁.mono (ℱ.le _) le_rfl).aestronglyMeasurable).mul
      hZ.integrable.aestronglyMeasurable) ?_
    filter_upwards [h.factor] with ω hw
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hZ.1 _)]
    exact mul_le_of_le_one_left (hZ.1 _) (hw.unit _ ⟨hs,hst.trans ht⟩)
  have hk : (fun ω => approx (y ω) (d ω) 0 T s t) =ᵐ[P]
      fun ω => y ω t - y ω s * Z ω := by
    filter_upwards [he] with ω hw
    rw [start hst ht,hw]
  have hb := ℱ.le s _ hA
  exact ⟨(hi.sub hj).integrableOn.congr (ae_restrict_of_ae hk.symm),by
    rw [integral_congr_ae (ae_restrict_of_ae hk),integral_sub hi.integrableOn hj.integrableOn,
      ← integral_indicator hb,← integral_indicator hb,← integral_indicator hb,← hZ.average (ℱ.le _) (h₁.indicator hA)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω => by by_cases he : ω ∈ A <;> simp [he])⟩

lemma telescope_on (h : Rule P ℱ T K y d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hA : MeasurableSet[ℱ s] A) (n) :
    Integrable (fun ω => approx (y ω) (d ω) n T s t) (P.restrict A) ∧
    (∫ ω, approx (y ω) (d ω) n T s t ∂P.restrict A) =
      (∫ ω, y ω t ∂P.restrict A) - (∫ ω, y ω s ∂P.restrict A) := by
  induction n generalizing s t with
  | zero => exact h.first_on hs hst ht hA
  | succ n ih =>
    have hl : s ≤ (s+t)/2 := by linarith
    have hr : (s+t)/2 ≤ t := by linarith
    obtain ⟨hi,he⟩ := ih hs hl (hr.trans ht) hA
    obtain ⟨hj,hf⟩ := ih (hs.trans hl) hr ht (ℱ.mono hl _ hA)
    have hh : (fun ω => approx (y ω) (d ω) (n+1) T s t) =ᵐ[P.restrict A]
        fun ω => approx (y ω) (d ω) n T s ((s+t)/2) +
          approx (y ω) (d ω) n T ((s+t)/2) t :=
      ae_restrict_of_ae <| h.factor.mono fun ω hw => (good (y ω) hw.int).split hs hst ht _ _
    exact ⟨(hi.add hj).congr hh.symm,by rw [integral_congr_ae hh,integral_add hi hj,he,hf]; ring⟩

theorem integrate_on (h : Rule P ℱ T K y d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => ∫ r in Ioc s t, y ω r * d ω r) (P.restrict A) ∧
    (∫ ω, y ω t ∂P.restrict A) - (∫ ω, y ω s ∂P.restrict A) =
      ∫ ω, (∫ r in Ioc s t, y ω r * d ω r) ∂P.restrict A := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-K) K) sec_cont.continuousOn
  have hb (z) (hz : z ∈ Icc (-K) K) : |sec z| ≤ max C 0 :=
    (Real.norm_eq_abs _).ge.trans ((hC z hz).trans (le_max_left _ _))
  have hf := h.telescope_on hs hst ht hA
  have hi n := (hf n).1.aestronglyMeasurable
  have hd n := ae_restrict_of_ae (s := A) <| h.factor.mono fun ω hw => hw.bound hs hst ht (le_max_right _ _) hb n
  have hl := ae_restrict_of_ae (s := A) <| h.factor.mono fun ω hw => hw.limit hs hst ht hb
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hi hl,
    hasFiniteIntegral_of_dominated_convergence
      (integrable_const _).hasFiniteIntegral hd hl⟩,?_⟩
  have he := tendsto_integral_of_dominated_convergence _ hi (integrable_const _) hd hl
  simpa only [fun n => (hf n).2,tendsto_const_nhds_iff] using he

end Rule
end StableHeat.SPDE.Mesh


