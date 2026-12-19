import StableHeat.Growth

/-! Control of the common part for bounded observations of the state, including the heat forecasts. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {G : ℝ → ℝ} {C : ℝ}
def credit (a d : ℝ) (G : ℝ → ℝ) (C : ℝ) (μ ν : State) (t : ℝ) (ω : World) :=
  let X := state a d μ t ω
  let Y := state a d ν t ω
  (mass X + mass Y - |eval Y G-eval X G| / C) / 2

lemma credit_meas {E : Type*} [MeasurableSpace E] {u v : E → State} {y : E → ℝ}
    {w : E → World} (hG : BB G) (a d C) (hu : Measurable u) (hv : Measurable v)
    (hy : Measurable y) (hw : Measurable w) :
    Measurable fun i => credit a d G C (u i) (v i) (y i) (w i) := by
  have hu' := mstate_of a d hu hy hw
  have hv' := mstate_of a d hv hy hw
  exact (((mass_meas.comp hu').add (mass_meas.comp hv')).sub
    ((continuous_abs.measurable.comp (((eval_meas hG).comp hv').sub
      ((eval_meas hG).comp hu'))).div_const _)).div_const _

lemma credit_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hG : BB G) (C μ ν) (ht : 0 ≤ t) :
    Integrable (credit a d G C μ ν t) (base a) :=
  (((mass_moment ha hd μ ht).int.add (mass_moment ha hd ν ht).int).sub
    (((eval_int ha hd ν ht hG).sub (eval_int ha hd μ ht hG)).abs.div_const C)).div_const 2

lemma credit_le {η : State} (hμ : (η : Measure ℝ) ≤ μ) (hν : (η : Measure ℝ) ≤ ν)
    (hG : BB G) (hC : 0 < C) (hB : ∀ x, |G x| ≤ C) :
    mass η ≤ (mass μ + mass ν - |eval ν G - eval μ G|/C)/2 := by
  have bound {m : State} (h : (η : Measure ℝ) ≤ m) :
      |eval m G-eval η G| ≤ C*(mass m-mass η) := by
    rw [← Growth.difference,Growth.difference_integral h hG]
    refine abs_integral_le_integral_abs.trans ?_
    have he : Growth.difference m η (fun y => |G y|) ≤ C*(mass m-mass η) :=
      Growth.diff_bound h ⟨continuous_abs.measurable.comp hG.meas,C,
        fun y => by rw [abs_abs]; exact hB _⟩ hB
    rwa [Growth.difference_integral (V := fun y => |G y|) h ⟨continuous_abs.measurable.comp hG.meas,C,
        fun y => by rw [abs_abs]; exact hB _⟩] at he
  have he : |eval ν G - eval μ G| / C ≤ mass μ+mass ν-2*mass η := by
    rw [div_le_iff₀ hC]
    linarith only [abs_sub_le (eval ν G) (eval η G) (eval μ G),bound hν,
      (abs_sub_comm (eval η G) (eval μ G)).trans_le (bound hμ)]
  linarith

lemma credit_rep (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t)
    (hG : BB G) (hC : 0 < C) (hB : ∀ x, |G x| ≤ C)
    (hf : Represents μ f) (hg : Represents ν g) :
    (∫ x, min (f x) (g x)) ≤ ∫ w, credit a d G C μ ν t w ∂base a := by
  let ρ := volume.withDensity (fun x => ENNReal.ofReal (min (f x) (g x)))
  have hf' : ρ ≤ (μ : Measure ℝ) := by
    rw [hf.rep]
    exact withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hg' : ρ ≤ (ν : Measure ℝ) := by
    rw [hg.rep]
    exact withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  let η : State := ⟨ρ,⟨(hf' univ).trans_lt (measure_lt_top _ _)⟩⟩
  have hη : Represents η (fun x => min (f x) (g x)) :=
    ⟨hf.meas.min hg.meas,fun x => le_min (hf.nn x) (hg.nn x),rfl⟩
  have he : (∫ x, min (f x) (g x)) = mass η := by
    simpa [pair] using (hη.eval (fun _ => 1)).symm
  rw [he,← mass_mean ha hd η ht]
  refine integral_mono_ae (mass_moment ha hd η ht).int (credit_int ha hd hG C μ ν ht) ?_
  filter_upwards [good ha hd μ,good ha hd ν,good ha hd η] with w hμ hν hy
  exact credit_le (state_order (μ := η) (zero_lt_one.trans ha.1) hd.le hf' hy hμ t)
    (state_order (μ := η) (zero_lt_one.trans ha.1) hd.le hg' hy hν t) hG hC hB

lemma credit_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hG : BB G) (hC : 0 < C) (hB : ∀ x, |G x| ≤ C) (μ ν) (hs : 0 < s) (hst : s ≤ t) :
    (∫ x, ∫ ω, overlap a d μ ν s (ω,x) ∂base a ∂volume) ≤
      ∫ ω, credit a d G C μ ν t ω ∂base a := by
  let X (ω) := (state a d μ s ω,state a d ν s ω)
  let φ (y : State × State) := credit a d G C y.1 y.2 (t-s)
  have hm : Measurable[flow a s] X := (adapted _ _ _ _).prodMk (adapted _ _ _ _)
  have hp : Measurable (Function.uncurry φ) :=
    (credit_meas hG _ _ _ measurable_fst.fst measurable_fst.snd measurable_const measurable_snd)
  have he : credit a d G C μ ν t =ᵐ[base a] fun ω => φ (X ω) (future a s ω) := by
    filter_upwards [restart ha hd μ hs.le,restart ha hd ν hs.le] with ω hu hv
    have h₁ := hu.state_eq (sub_nonneg.mpr hst)
    have h₂ := hv.state_eq (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h₁ h₂
    unfold credit
    rw [h₁,h₂]
    rfl
  have hi := ((credit_int ha hd hG C μ ν (hs.le.trans hst)).congr he)
  rw [integral_congr_ae he,future_integral (φ := φ) hs.le hm hp hi,
    ← integral_prod_symm _ (overlap_int ha hd μ ν hs),integral_prod _ (overlap_int ha hd μ ν hs)]
  have hj := ((future_joint hs.le hm).integrable_comp hp.aestronglyMeasurable).mp hi
  have hu := (integrable_map_measure
    hj.integral_prod_left.aestronglyMeasurable
    (hm.mono ((flow a).le _) le_rfl).aemeasurable).mp hj.integral_prod_left
  refine integral_mono_ae (overlap_int ha hd μ ν hs).integral_prod_left hu ?_
  filter_upwards [rep_at ha hd μ hs,rep_at ha hd ν hs] with ω hf hg
  exact credit_rep ha hd (sub_nonneg.mpr hst) hG hC hB hf hg

end StableHeat.Cut

