import StableHeat.Restart.Insert
import StableHeat.Restart.Parameters
import StableHeat.Ordered.Twin

/-! The common part at a positive time gives a lower bound on the expected common mass at every later time. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


lemma rep_at (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    ∀ᵐ ω ∂base a, Represents (state a d μ t ω) (density a d μ t ω) := by
  filter_upwards [represents_at ha hd μ ht] with ω he
  exact ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,he⟩

def blend (a d : ℝ) (μ ν : State) (t : ℝ) (ω : World) :=
  min (mass (state a d μ t ω)) (mass (state a d ν t ω))

lemma blend_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (ht : 0 ≤ t) :
    Integrable (blend a d μ ν t) (base a) :=
  (mass_moment ha hd μ ht).int.inf (mass_moment ha hd ν ht).int

lemma blend_rep (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t)
    (hf : Represents μ f) (hg : Represents ν g) :
    (∫ x, min (f x) (g x)) ≤ ∫ w, blend a d μ ν t w ∂base a := by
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
  refine integral_mono_ae (mass_moment ha hd η ht).int (blend_int ha hd μ ν ht) ?_
  filter_upwards [good ha hd μ,good ha hd ν,good ha hd η] with w hμ hν hy
  exact le_min (Growth.mass_le (state_order (μ := η) (zero_lt_one.trans ha.1) hd.le hf' hy hμ t))
    (Growth.mass_le (state_order (μ := η) (zero_lt_one.trans ha.1) hd.le hg' hy hν t))

def overlap (a d : ℝ) (μ ν : State) (s : ℝ) (q : World × ℝ) :=
  min (density a d μ s q.1 q.2) (density a d ν s q.1 q.2)

lemma overlap_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hs : 0 < s) :
    Integrable (overlap a d μ ν s) ((base a).prod volume) :=
  (mdens_budget ha hd μ hs).int.inf (mdens_budget ha hd ν hs).int

lemma blend_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hs : 0 < s) (hst : s ≤ t) :
    (∫ x, ∫ ω, overlap a d μ ν s (ω,x) ∂base a ∂volume) ≤
      ∫ ω, blend a d μ ν t ω ∂base a := by
  let X (ω) := (state a d μ s ω,state a d ν s ω)
  let φ (y : State × State) := blend a d y.1 y.2 (t-s)
  have hm : Measurable[flow a s] X := (adapted _ _ _ _).prodMk (adapted _ _ _ _)
  have hp : Measurable (Function.uncurry φ) :=
    (mass_meas.comp (mstate_of a d measurable_fst.fst measurable_const measurable_snd)).min
      (mass_meas.comp (mstate_of a d measurable_fst.snd measurable_const measurable_snd))
  have he : blend a d μ ν t =ᵐ[base a] fun ω => φ (X ω) (future a s ω) := by
    filter_upwards [restart ha hd μ hs.le,restart ha hd ν hs.le] with ω hu hv
    have h₁ := hu.state_eq (sub_nonneg.mpr hst)
    have h₂ := hv.state_eq (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h₁ h₂
    unfold blend
    rw [h₁,h₂]
    rfl
  have hi := ((blend_int ha hd μ ν (hs.le.trans hst)).congr he)
  rw [integral_congr_ae he,future_integral (φ := φ) hs.le hm hp hi,
    ← integral_prod_symm _ (overlap_int ha hd μ ν hs),integral_prod _ (overlap_int ha hd μ ν hs)]
  have hj := ((future_joint hs.le hm).integrable_comp hp.aestronglyMeasurable).mp hi
  have hu := (integrable_map_measure
    hj.integral_prod_left.aestronglyMeasurable
    (hm.mono ((flow a).le _) le_rfl).aemeasurable).mp hj.integral_prod_left
  refine integral_mono_ae (overlap_int ha hd μ ν hs).integral_prod_left hu ?_
  filter_upwards [rep_at ha hd μ hs,rep_at ha hd ν hs] with ω hf hg
  exact blend_rep ha hd (sub_nonneg.mpr hst) hf hg

end StableHeat.Cut
