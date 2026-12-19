import checks.RationalRain

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {Q : Measure Record} {A : Set Record} {f : Mark → ℝ}

structure Law (a : ℝ) (Q : Measure Record) : Prop where
  support : ∀ᵐ R ∂Q, ∀ᵐ p ∂marks R, 0 < p.1 ∧ 0 < p.2.2
  rat : OnRationals a Q

lemma Law.shared (h : Law a Q) [IsProbabilityMeasure Q] : Q.map marks = Counting.shared a := by
  have hf : factorized a 0 Q := by simpa using h.rat 0 (by norm_num)
  have hh := hf.conditional (MeasurableSet.univ : MeasurableSet[history 0] univ)
  rw [Measure.restrict_univ,measure_univ,one_smul,
    Measure.map_congr (after_zero h.support),Measure.map_congr (after_zero (Cloud.support a))] at hh
  exact hh

lemma msupport : MeasurableSet {R | ∀ᵐ p ∂marks R, 0 < p.1 ∧ 0 < p.2.2} := by
  let D := {p : Mark | ¬(0 < p.1 ∧ 0 < p.2.2)}
  have hD : MeasurableSet D := by
    apply MeasurableSet.compl (s := {p : Mark | 0 < p.1 ∧ 0 < p.2.2})
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (β := ℝ × ℝ))).inter
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (show Measurable (fun p : Mark => p.2.2)
        from measurable_snd.snd))
  simp only [ae_iff]
  exact measurableSet_eq_fun ((Measure.measurable_coe hD).comp mmarks) measurable_const

variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

lemma branch_ae (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y)
    (hb : Measurable B) {C : Record → Prop} (hc : MeasurableSet {R | C R})
    (h : ∀ᵐ w ∂P, C (encode N X Y w)) :
    ∀ᵐ i ∂P.map B, ∀ᵐ R ∂branch N X Y B i, C R := by
  refine Measure.ae_ae_of_ae_comp (κ := branch N X Y B) ?_
  rw [branch,condDistrib_comp_map hb.aemeasurable (mencode N hx hy).aemeasurable]
  exact (ae_map_iff (mencode N hx hy).aemeasurable hc).mpr h

theorem branch_good (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y)
    (hb : Measurable[ℱ 0] B) : ∀ᵐ i ∂P.map B, Law a (branch N X Y B i) := by
  have hs := branch_ae N hx hy (hb.mono (ℱ.le _) le_rfl) msupport (by
    filter_upwards [recover_marks N X Y,N.support] with w hw he
    simp only [comp_apply] at hw
    rw [hw]
    exact he)
  have hr : ∀ᵐ i ∂P.map B, OnRationals a (branch N X Y B i) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => factorized_ae N hx hy hb hq
  exact (hs.and hr).mono fun _ h => ⟨h.1,h.2⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.Law.shared
#print axioms StableHeat.Restart.branch_ae
#print axioms StableHeat.Restart.branch_good

