import checks.GapBounds
import StableHeat.Forecast.Right
import StableHeat.Weight.Param

/-! Joint measurability and normalization on the space-time rectangle of (4.5). -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 


abbrev rect := Icc (1/2:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

lemma exact_rectangle : sample = (volume.prod volume).restrict rect := by
  rw [sample,places,times,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_congr_set (μ := (volume : Measure ℝ)) (Ioc_ae_eq_Icc (a := -1) (b := 1)),
    Measure.prod_restrict]

lemma rectangle : ∀ᵐ q ∂sample, q ∈ rect := by
  rw [exact_rectangle]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

omit [IsProbabilityMeasure P] in
lemma version (B : Segment N μ X u 1) :
    ∃ X' : Path Ω, Measurable (fun z : Ω × ℝ => X' z.2 z.1) ∧
      ∀ᵐ w ∂P, ∀ r ≥ 0, X' r w = X r w := by
  classical
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp B.cadlag)
  let X' : Path Ω := fun r w => if w ∈ S then μ else X (max r 0) w
  refine ⟨X',Joint.joint_right (X := X') ?_ ?_,?_⟩
  · intro r
    exact Measurable.ite hm measurable_const
      ((B.adapted _ (le_max_right _ _)).mono (ℱ.le _) le_rfl)
  · intro w
    by_cases hw : w ∈ S
    · simp only [X',ite_eq_left hw]
      exact continuous_const.isRightContinuous
    · simp only [X',ite_eq_right hw]
      exact (not_not.mp (mt (@hs w) hw) :
        IsCadlag (fun r => X (max r 0) w)).isRightContinuous
  · filter_upwards [ae_iff.mpr (show P {ω | ¬ ω ∉ S} = 0 by simpa)] with w hw
    intro r hr
    simp only [X',ite_eq_right hw,max_eq_left hr]

lemma moving {I : Type*} [MeasurableSpace I] {U : I → State} {T x s : I → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (hu : Measurable U)
    (ht : Measurable T) (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun i => transform (cone a (T i) (x i) (s i)) (U i)) := by
  unfold transform
  refine (Physical.param_eval hu (f := fun i => cone a (T i) (x i) (s i)) ?_).neg.exp
  exact profile_meas ha ((ht.sub hs).comp measurable_fst) (hx.comp measurable_fst) measurable_snd

def initial (μ η : State) (a z h : ℝ) (b : ℝ × ℝ) := start μ η a z h b.1 b.2
def normGap (μ η : State) (a z h : ℝ) := ∫ b, initial μ η a z h b ∂sample
def terminal (X Y : Path Ω) (a z h : ℝ) (b : (ℝ × ℝ) × Ω) :=
  G X Y a z h b.1.1 b.1.2 b.1.1 b.2
def jointLaw (P : Measure Ω) (X Y : Path Ω) (μ η : State) (a z h : ℝ) :=
  (sample.prod P).withDensity fun b =>
    ENNReal.ofReal (terminal X Y a z h b / normGap μ η a z h)

lemma initial_meas (ha : a ∈ Ioo (1:ℝ) 2) (μ η z h) :
    Measurable (initial μ η a z h) := by
  have h₁ (ρ : State) := moving ha (I := ℝ × ℝ) (measurable_const (a := ρ))
    (measurable_fst.add (measurable_const (a := h))) measurable_snd (measurable_const (a := (0:ℝ)))
  exact ((h₁ η).sub (h₁ μ)).div_const z

omit [IsProbabilityMeasure P] in
lemma terminal_meas (H : Twin N μ η X Y u u') (z h) :
    AEMeasurable (terminal X Y a z h) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hs : Measurable (fun b : (ℝ × ℝ) × Ω => (b.2,b.1.1)) := measurable_snd.prodMk ht
  have hm : Measurable (terminal X' Y' a z h) :=
    ((moving H.ha (hy.comp hs) (ht.add measurable_const) he ht).sub
      (moving H.ha (hx.comp hs) (ht.add measurable_const) he ht)).div_const z
  refine hm.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with b hb hω
  have ht₀ : 0 ≤ b.1.1 := le_trans (by norm_num) hb.1.1
  simp only [terminal,G,hω.1 _ ht₀,hω.2 _ ht₀]

theorem normalize (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    Integrable (initial μ η a z h) sample ∧
      normGap μ η a z h ∈ Icc (floorGap a R D) (hi a D) := by
  have he : ∀ᵐ b ∂sample, initial μ η a z h b ∈ Icc (floorGap a R D) (hi a D) :=
    rectangle.mono fun _ hb => start_bounds q hd hz hy hm hh hb.1 hb.2
  have hf := floor_pos H.ha hd R
  have hi' := Integrable.of_bound (μ := sample)
    (initial_meas H.ha μ η z h).aestronglyMeasurable (hi a D)
    (he.mono fun _ hb => (Real.norm_of_nonneg (hf.le.trans hb.1)).le.trans hb.2)
  have hi₁ := integral_mono_ae (integrable_const (floorGap a R D)) hi' (he.mono fun _ hb => hb.1)
  have hi₂ := integral_mono_ae hi' (integrable_const (hi a D)) (he.mono fun _ hb => hb.2)
  simp only [integral_const,sample_size,one_smul] at hi₁ hi₂
  exact ⟨hi',hi₁,hi₂⟩

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.terminal_meas
#print axioms StableHeat.Growth.Laplace.normalize

