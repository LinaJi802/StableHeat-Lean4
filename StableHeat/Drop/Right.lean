import StableHeat.Drop.First

/-! Passage from a finite set of observation times to an entire interval by right continuity. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


variable {Q : Measure Ω} [IsProbabilityMeasure Q]

def checkTime (s t : ℝ) (q : ℚ) := min t (max s (q:ℝ))

lemma check_mem (hst : s ≤ t) (q) : checkTime s t q ∈ Icc s t :=
  ⟨le_min hst (le_max_left ..),min_le_left ..⟩

lemma check_right (hs : 0 ≤ s) (hr : r ∈ Icc s t) (hf : IsRightContinuous (fun v => f (max v 0)))
    (h : ∀ q, c ≤ f (checkTime s t q)) : c ≤ f r := by
  rcases hr.2.eq_or_lt with he|he
  · obtain ⟨q,hq⟩ := exists_rat_gt t
    simpa only [he,checkTime,min_eq_left (hq.le.trans (le_max_right _ _))] using h q
  by_contra! hl
  have hp : f (max r 0) < c := by rwa [max_eq_left (hs.trans hr.1)]
  obtain ⟨v,hv,hg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hf r).tendsto.eventually (gt_mem_nhds hp))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show r < v from hv) he)
  have hi : f (max (q:ℝ) 0) < c :=
    hg (show (q:ℝ) ∈ Ioc r v from ⟨hq,hq'.le.trans (min_le_left ..)⟩)
  have hn := hr.1.trans hq.le
  rw [max_eq_left (hs.trans hn)] at hi
  have hm := h q
  rw [checkTime,max_eq_right hn,min_eq_right (hq'.le.trans (min_le_right ..))] at hm
  exact hi.not_ge hm

omit [IsProbabilityMeasure P] in
lemma Backed.down (W₀ : Backed P ℱ Q D₀ m₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : 0 ≤ c) :
    Likely Q c (fun ω => ∀ r ∈ Icc s t, c*D₀ s ω ≤ D₀ r ω) := by
  classical
  let E (I : Finset ℚ) := ⋃ r ∈ I.image (checkTime s t), breach D₀ s c r
  have hi (I : Finset ℚ) : Q.real (E I) ≤ c := by
    have hh : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
    have hb r (hr : r ∈ I.image (checkTime s t)) : r ∈ Icc s 1 := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
      exact Icc_subset_Icc_right ht (check_mem hst q)
    refine le_of_mul_le_mul_right ((W₀.finite hh c _ hb).trans ?_) W₀.pos
    rw [← W₀.mean _ hh]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (W₀.int _ hh) (W₀.nn _ hh)) hc
  have hm : Monotone E := by
    intro I K h ω hw
    obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨r,Finset.image_mono _ h hr,hω⟩
  have he : Q.real (⋃ I, E I) ≤ c :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iUnion_atTop (μ := Q) hm)) (Eventually.of_forall hi)
  have hu : Likely Q c (fun ω => ω ∉ ⋃ I, E I) := by
    simpa only [Likely,not_not,ofPred_mem_eq] using he
  refine hu.lift (W₀.right.mono fun ω hω hh r hr =>
    check_right (f := fun v => D₀ v ω) hs hr hω (fun q => ?_))
  exact le_of_not_gt (fun h => hh (mem_iUnion.mpr ⟨{q},mem_iUnion₂.mpr
    ⟨checkTime s t q,Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),h⟩⟩))

end StableHeat.Growth
