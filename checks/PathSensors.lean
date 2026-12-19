import checks.LocalPath

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

def Detected {Ω : Type*} (X Y : Path Ω) (u u' : Density Ω)
    (a h : ℝ) (w : (ℝ × ℝ) × Ω) (E : ℝ) :=
  ∃ D' : ℝ → ℝ, Sensors a D' (remaining h w) (fun _ => w.1.2) (coefficient h)
      (fun t => u (oldTime h w t) w.2) (fun t => u' (oldTime h w t) w.2) ∧
    D' =ᵐ[volume.restrict (Ioc (0:ℝ) E)] testGap X Y a h w

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z


lemma coefficient_meas (h : ℝ) : Measurable (coefficient h) := by
  unfold coefficient
  exact Measurable.ite (show MeasurableSet {t | t ≤ ell h/2} from measurableSet_Iic)
    measurable_const measurable_const

omit [IsProbabilityMeasure P] in
lemma density_sensors (H : Twin N μ η X Y u u') (hw : Wide a h) (w : (ℝ × ℝ) × Ω)
    (D' : ℝ → ℝ) (h₁ : Measurable D') :
    Sensors a D' (remaining h w) (fun _ => w.1.2) (coefficient h)
      (fun t => u (oldTime h w t) w.2) (fun t => u' (oldTime h w t) w.2) := by
  have ht : Measurable (oldTime h w) := by unfold oldTime age; fun_prop
  have hd (v : Density Ω) (hp : Predictable ℱ v) :
      Measurable (Function.uncurry (fun t => v (oldTime h w t) w.2)) :=
    hp.meas.comp (((ht.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hr : Measurable (remaining h w) := by
    unfold remaining
    exact measurable_const.sub ht
  exact ⟨hw.alpha,hd _ H.high.predictable,hd _ H.low.predictable,h₁,hr,
    measurable_const,coefficient_meas h⟩

omit m in
lemma gap_version (hw : Wide a h) {X' Y' : Path Ω} {w : (ℝ × ℝ) × Ω}
    (hw' : Live X Y u u' a z h w) (hh : agrees X Y X' Y' w.2) :
    testGap X' Y' a h w =ᵐ[volume.restrict (Ioc (0:ℝ) (S₁ w).E)] testGap X Y a h w := by
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun t ht' => ?_
  have hs' := (hw.actual hw'.inRect.1 (show t ∈ Icc 0 (spanTime h w.1.1) from
    ⟨ht'.1.le,ht'.2.trans (hw'.bounds (Z := Z) hw).2.2⟩)).1.1
  simp only [testGap,hh.1 _ hs',hh.2 _ hs']

theorem detected_ae (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ))) :
    ∀ᵐ w ∂G₀, Covered X Y u u' a h w (S₁ w).E ∧ Detected X Y u u' a h w (S₁ w).E := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hu : G₀ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hv := (Measure.quasiMeasurePreserving_snd (μ := sample)).ae
    ((hx'.and hy'').and H.high.cadlag)
  have hF := (Both.F_bb H.ha).meas
  have h₁ : Measurable (Function.uncurry (testGap X' Y' a h)) :=
    (zoom_read hx hF a h).sub (zoom_read hy' hF a h)
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,hu.ae_le hv] with w hw' hf
  have h₂ := h₁.comp ((measurable_const (a := w)).prodMk (measurable_id' (α := ℝ)))
  have h₃ := density_sensors H hw w (testGap X' Y' a h w) h₂
  have h₄ := hw'.covered (Z := Z) hw hs ⟨q.positive,hz⟩ hf.2
  exact ⟨h₄,testGap X' Y' a h w,h₃,gap_version (Z := Z) hw hw' hf.1⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.detected_ae

