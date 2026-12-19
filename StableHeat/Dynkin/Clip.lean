import StableHeat.Dynkin.Kernel

/-! Stopped density sections and their time integrals. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat

def clip (v : ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ) : ℝ → ℝ :=
  if r ≤ v then f r else fun _ => 0

def halfLap (φ : ℝ → ℝ) := fun y => 1/2 * lap φ y
variable {a B s t v T : ℝ} {f : ℝ → ℝ → ℝ} {d φ : ℝ → ℝ}
lemma clip_meas (h : Measurable (Function.uncurry f)) (v : ℝ) :
    Measurable (Function.uncurry (clip v f)) := by
  change Measurable (fun w : ℝ × ℝ => clip v f w.1 w.2)
  simpa only [Function.uncurry,clip,ite_apply] using!
    Measurable.ite (p := fun w : ℝ × ℝ => w.1 ≤ v)
      (measurableSet_le measurable_fst measurable_const) h (measurable_const (a := (0:ℝ)))

lemma clip_nn (h : ∀ r x, 0 ≤ f r x) (v r x) : 0 ≤ clip v f r x := by
  unfold clip; split <;> simp [h]

lemma clip_slice (v : ℝ) {r} (h : Slice (f r)) : Slice (clip v f r) := by
  unfold clip; split
  · exact h
  · exact Slice.zero

lemma clipped_interval (s t v : ℝ) : Iic v ∩ Ioc s t = Ioc (min s v) (min t v) := by
  ext r
  simp only [mem_inter_iff,mem_Iic,mem_Ioc,min_lt_iff,le_min_iff]
  grind

lemma clip_integral {F : (ℝ → ℝ) → ℝ} (hz : F (fun _ => 0) = 0) (f s t v) :
    (∫ r in Ioc s t, F (clip v f r)) = ∫ r in Ioc (min s v) (min t v), F (f r) := by
  rw [← clipped_interval,← Measure.restrict_restrict measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases he : r ≤ v <;> simp [clip,he,hz]

lemma halfLap_pair (f φ : ℝ → ℝ) : pair f (halfLap φ) = 1/2 * pair f (lap φ) := by
  simp only [pair,halfLap,mul_left_comm (f _) (1/2),integral_const_mul]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ} {ω : Ω}

def sectionAt (u : Density Ω) (ω : Ω) := fun r => u r ω

structure Valid (X : Path Ω) (u : Density Ω) (ω : Ω) (T : ℝ) : Prop where
  cad : IsCadlag (fun r => X (max r 0) ω)
  rep : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), Represents (X r ω) (u r ω)

lemma valid (h : Segment N μ X u T) : ∀ᵐ ω ∂P, Valid X u ω T := by
  filter_upwards [h.cadlag,Measure.ae_ae_of_ae_prod (h.slices le_rfl)] with ω hc he
  exact ⟨hc,he⟩

omit m in
lemma Valid.total (h : Valid X u ω T) :
    IntegrableOn (fun r => SPDE.total (u r ω)) (Ioc 0 T) :=
  (along_mass h.cad le_rfl T).congr (h.rep.mono fun _ hw => hw.total.symm)

omit m in
lemma Valid.clip_total (h : Valid X u ω T) (v) :
    IntegrableOn (fun r => SPDE.total (clip v (sectionAt u ω) r)) (Ioc 0 T) := by
  have hi := Integrable.indicator h.total (s := Iic v) measurableSet_Iic
  refine hi.congr (ae_of_all _ fun r => ?_)
  by_cases he : r ≤ v <;> simp [sectionAt,clip,he,SPDE.total]

lemma Valid.pair (h : Valid X u ω T) (hu : Predictable ℱ u) (v)
    (hd : Bounded B d) :
    IntegrableOn (fun r => SPDE.pair (clip v (sectionAt u ω) r) d) (Ioc 0 T) := by
  refine ((h.clip_total v).const_mul B).mono'
    (pair_meas (clip_meas (hu.section ω) v) hd.meas).aestronglyMeasurable ?_
  filter_upwards [h.rep] with r hr
  rw [Real.norm_eq_abs]
  exact (clip_slice (f := sectionAt u ω) v hr.slice).bound hd.bb hd.norm

omit m in
lemma Valid.drift (h : Valid X u ω T) (hs : 0 ≤ s) (ht : t ≤ T) (v φ) :
    (∫ r in Ioc s t, SPDE.pair (clip v (sectionAt u ω) r) (halfLap φ)) =
      SPDE.drift X φ ω (min s v) (min t v) := by
  rw [clip_integral (F := fun f => SPDE.pair f (halfLap φ)) (by simp [SPDE.pair])]
  simp only [SPDE.drift,halfLap_pair,integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  have hh := ae_mono (Measure.restrict_mono_set volume
    ((Grid.stopped_subset (v := v) (s := s) (t := t)).trans (Ioc_subset_Ioc hs ht))) h.rep
  filter_upwards [hh] with r hw
  exact (hw.eval _).symm

omit m in
lemma Valid.control (h : Valid X u ω T) (hv : 0 ≤ v)
    (hc : (∫ r in Ioc 0 v, mass (X r ω)) ≤ B) :
    (∫ r in Ioc 0 T, SPDE.total (clip v (sectionAt u ω) r)) ≤ B := by
  rw [clip_integral (F := SPDE.total) (by simp [SPDE.total]),min_eq_left hv]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    ((control_part h.cad (s := 0) le_rfl (min_le_right T v)).trans hc)
  filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right
    (min_le_left T v))) h.rep] with r hw
  exact hw.total

end StableHeat.SPDE.Dynkin
