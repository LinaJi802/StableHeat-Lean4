import StableHeat.Dynkin.Rule
import StableHeat.SPDE.Surface

/-! Observing a weakly càdlàg solution at the minimum of a fixed time and
a stopping time. Only deterministic-time adaptedness is used. -/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Topology Filter Poisson Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t v H : ℝ} {N : Noise a P ℱ}
  {μ : State} {X : Path Ω} {u : Density Ω} {τ : ℕ → Ω → ℝ}
  {g : State → ℝ} {q : ℝ → State}

lemma Cad.stopped_right (h : Cad q) (hg : Continuous g) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    ContinuousWithinAt (fun r => g (q (min r v))) (Ici s) s := by
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.mp
    (IsCadlag.continuous_comp h hg).isRightContinuous (min s v)
  have hl : Tendsto (fun r => min r v) (𝓝[≥] s) (𝓝[≥] (min s v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id'.min continuous_const).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact min_le_min_right _ (show s ≤ r from hr)
  have hh := hc.tendsto.comp hl
  simp only [Function.comp_apply,max_eq_left (le_min hs hv)] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,max_eq_left (le_min (hs.trans hr) hv)]

lemma Localization.clipped (hl : Localization P ℱ X τ) (n : ℕ) (t : ℝ) :
    Measurable[ℱ t] (fun ω => min t (τ n ω)) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : t ≤ r
  · have e : (fun ω => min t (τ n ω)) ⁻¹' Iic r = univ :=
      eq_univ_of_forall fun ω => (min_le_left _ _).trans hr
    rw [e]; exact MeasurableSet.univ
  · have e := ℱ.mono (lt_of_not_ge hr).le _ ((hl.stopping n).measurableSet_le r)
    simpa only [preimage_ofPred_eq,Iic,min_le_iff,hr,false_or,WithTop.coe_le_coe] using e

lemma Segment.sampled (h : Segment N μ X u H) (hg : Measurable g) (ht : 0 ≤ t)
    {σ : Ω → ℝ} (hσ : Measurable[ℱ t] σ) (n) {b c : ℝ} (hbc : b ≤ c) (hc : c ≤ t) :
    Measurable[ℱ t] (fun ω => g (X (max (cell n b c (σ ω)).2 0) ω)) := by
  induction n generalizing b c with
  | zero =>
    simp only [cell]
    exact hg.comp ((h.adapted _ (le_max_right _ _)).mono
      (ℱ.mono (max_le hc ht)) le_rfl)
  | succ n ih =>
    have hb : b ≤ (b+c)/2 := by linarith
    have hh : (b+c)/2 ≤ c := by linarith
    simp only [cell]
    classical
    convert Measurable.ite (p := fun ω => σ ω ≤ (b+c)/2) (measurableSet_le hσ (measurable_const (a := (b+c)/2)))
      (ih hb (hh.trans hc)) (ih hh hc) using 1
    · ext ω; split <;> rfl
    · exact fun _ => inferInstance

lemma Segment.stopped_meas (h : Segment N μ X u H) (hl : Localization P ℱ X τ) (n)
    (hg : Continuous g) (hm : Measurable g) (ht : 0 ≤ t) :
    Measurable[ℱ t] (fun ω => g (X (min t (τ n ω)) ω)) := by
  let _ := N.complete
  apply measurable_lim (P := P) (fun k => h.sampled hm ht (hl.clipped n t)
    k (show -1 ≤ t by linarith) le_rfl)
  filter_upwards [h.cadlag] with ω hw
  have he := isRightContinuous_iff_continuousWithinAt_Ici.mp
    (hw.continuous_comp hg).isRightContinuous (min t (τ n ω))
  have hx := le_min ht (hl.bounds n ω).1
  have hc := (converges (s := -1) (t := t) (r := min t (τ n ω))
    ⟨by linarith, min_le_left _ _⟩).2
  simpa only [Function.comp_apply,max_eq_left hx] using! he.tendsto.comp hc

end StableHeat.SPDE
