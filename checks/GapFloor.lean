import checks.GapRight

/-! Pathwise localization under the joint law, including a measurable grid
event so that no additional measurability of the lower envelope is needed. -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 


lemma backed (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < start μ η a z h t x) :
    Backed P ℱ (fiber P X Y μ η a z h t x) (stopG X Y a z h t x) (start μ η a z h t x) := by
  have h₁ s (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ min s t := le_min hs.1 ht.1
  refine ⟨he,fun s hs => (read H (h₁ _ hs) (min_le_right _ _) hh z x).mono
    (ℱ.mono (min_le_left _ _)) le_rfl,
    fun s hs => (bounds q ht.2 hh x).mono fun _ hw =>
      (hw _ ⟨h₁ _ hs,min_le_right _ _⟩).1,
    fun s hs => int H (h₁ _ hs) (min_le_right _ _) ht.2 hh _ _,
    fun s hs => mean H (h₁ _ hs) (min_le_right _ _) ht.2 hh _ _,?_,
    (withDensity_absolutelyContinuous _ _).ae_le (right H ht.1 hh z x)⟩
  intro s hs B hB
  rcases le_total s t with h|hst
  · rw [stopG,min_eq_left h,fiber_past q ht hh he ⟨hs.1,h⟩ hB,integral_div]
  · have hb : ∀ᵐ w ∂P, 0 ≤ G X Y a z h t x t w / start μ η a z h t x :=
      (bounds q ht.2 hh x).mono fun _ hw => div_nonneg (hw t ⟨ht.1,le_rfl⟩).1 he.le
    rw [stopG,min_eq_right hst,measureReal_def,fiber,withDensity_apply _ (ℱ.le _ _ hB),
      ← ofReal_integral_eq_lintegral_ofReal
        ((int H ht.1 le_rfl ht.2 hh z x).div_const _).integrableOn (ae_restrict_of_ae hb),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hb)),integral_div]

def gridGood (X Y : Path Ω) (a z h : ℝ) : Set ((ℝ × ℝ) × Ω) :=
  {b | ∃ n : ℕ, ∀ k : ℚ, 1/((n:ℝ)+1) ≤
    stopG X Y a z h b.1.1 b.1.2 (checkTime 0 1 k) b.2}

omit m in
lemma grid_iff {ω : Ω} (ht : 0 ≤ t)
    {X' Y' : Path Ω} (hx : ∀ s ≥ 0, X' s ω = X s ω) (hy : ∀ s ≥ 0, Y' s ω = Y s ω)
    (a z h x) :
    ((t,x),ω) ∈ gridGood X' Y' a z h ↔ ((t,x),ω) ∈ gridGood X Y a z h := by
  have he (k) := le_min (check_mem zero_le_one k).1 ht
  simp only [gridGood,mem_ofPred,stopG,G,hx _ (he _),hy _ (he _)]

lemma grid_meas (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hy : Measurable (fun z : Ω × ℝ => Y z.2 z.1)) (z h) :
    MeasurableSet (gridGood X Y a z h) := by
  rw [gridGood,ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k => measurableSet_le measurable_const ?_
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hr := (measurable_const (a := checkTime 0 1 k)).min ht
  have hs := (measurable_snd (α := ℝ × ℝ) (β := Ω)).prodMk hr
  exact ((moving ha (hy.comp hs) (ht.add measurable_const) he hr).sub
    (moving ha (hx.comp hs) (ht.add measurable_const) he hr)).div_const z

theorem grid_pos (q : Share H z) (hh : 0 < h) (hc : 0 < normGap μ η a z h)
    (hb : ∀ b ∈ rect, 0 < initial μ η a z h b) :
    ∀ᵐ b ∂jointLaw P X Y μ η a z h, b ∈ gridGood X Y a z h := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have hv : ∀ᵐ b ∂jointLaw P X Y μ η a z h, b ∈ gridGood X' Y' a z h := by
    rw [ae_iff]
    change jointLaw P X Y μ η a z h (gridGood X' Y' a z h)ᶜ = 0
    rw [disintegrate H hc hb (grid_meas H.ha hx hy z h).compl]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero ..)
    filter_upwards [rectangle] with b hq
    have ht : b.1 ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hq.1.1,hq.1.2⟩
    have hp := fiber_prob q ht hh (x := b.2) (hb b hq)
    have he : ∀ᵐ w ∂fiber P X Y μ η a z h b.1 b.2, (b,w) ∈ gridGood X' Y' a z h := by
      have hr := (backed q ht hh (x := b.2) (hb b hq)).uniform_positive
      have he : ∀ᵐ w ∂fiber P X Y μ η a z h b.1 b.2,
          (∀ s ≥ 0, X' s w = X s w) ∧ ∀ s ≥ 0, Y' s w = Y s w :=
        (withDensity_absolutelyContinuous _ _).ae_le (hx'.and hy')
      filter_upwards [hr,he] with w hw hv
      obtain ⟨δ,hδ,hp'⟩ := hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
      exact (grid_iff ht.1 hv.1 hv.2 _ _ _ _).mpr
        ⟨n,fun k => hn.le.trans (hp' _ (check_mem zero_le_one k))⟩
    exact mul_eq_zero_of_right _ (ae_iff.mp he)
  refine hv.mp ((withDensity_absolutelyContinuous (sample.prod P) _).ae_le ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
      Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with b hq hω
  exact (grid_iff (le_trans (by norm_num) hq.1.1) hω.1 hω.2 _ _ _ _).mp

/-- Both quantities are bounded away from zero over the full random
interval. The strictly positive lower bound can depend on the sample. -/
theorem localize (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᵐ b ∂jointLaw P X Y μ η a z h, b.1 ∈ rect ∧
      ∃ δ > 0, ∀ s ∈ Icc 0 b.1.1, δ ≤ G X Y a z h b.1.1 b.1.2 s b.2 ∧
        z * G X Y a z h b.1.1 b.1.2 s b.2 ≤
          difference (X s b.2) (Y s b.2) (cone a (b.1.1+h) b.1.2 s) := by
  obtain ⟨D,hd⟩ := roof H.ha
  obtain ⟨hc,hb⟩ := uniform q hd hz hy hm hh
  have hg := grid_pos q hh.1 hc hb
  refine hg.mp ((withDensity_absolutelyContinuous (sample.prod P) _).ae_le ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae (H.high.cadlag.and (H.low.cadlag.and H.order))]
    with b ht hw
  rintro ⟨n,hn⟩
  have hp : 0 ≤ b.1.1 := le_trans (by norm_num) ht.1.1
  have hr := right_at H.ha hw.1 hw.2.1 hp hh.1 z b.1.2
  refine ⟨ht,1/((n:ℝ)+1),by positivity,fun s hs => ?_⟩
  have hs' := Icc_subset_Icc_right ht.1.2 hs
  have hl := check_right (f := fun r => stopG X Y a z h b.1.1 b.1.2 r b.2) le_rfl hs' hr hn
  rw [stopG,min_eq_left hs.2] at hl
  exact ⟨hl,(score_bounds H.ha q.positive (lt_add_of_le_of_pos hs.2 hh.1)
    (hw.2.2 s hs') b.1.2).2⟩

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.localize

