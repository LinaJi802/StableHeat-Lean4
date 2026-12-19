import StableHeat.SPDE.Grid
import StableHeat.SPDE.Smooth

/-! Time-dependent spatial tests, pathwise integration on a compact strip. -/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Real Filter Topology Grid

abbrev Surface := ℝ → ℝ → ℝ
structure Regular (T : ℝ) (f : Surface) : Prop where
  space : ∀ r ∈ Icc 0 T, Continuous (f r)
  time : ∀ y, ContinuousOn (fun r => f r y) (Icc 0 T)
  bound : ∃ B ≥ 0, ∀ r ∈ Icc 0 T, ∀ x, |f r x| ≤ B

def Lap (f : Surface) : Surface := fun r => lap (f r)
def power (a : ℝ) (f : Surface) : Surface := fun r y => f r y ^ a

structure Curve (T : ℝ) (f d : Surface) : Prop where
  base : Regular T f
  time : Regular T d
  space : Regular T (Lap f)
  smooth : ∀ r ∈ Icc 0 T, Smooth (f r)
  nonneg : ∀ r ∈ Icc 0 T, ∀ y, 0 ≤ f r y
  evolve : ∀ s ≥ 0, ∀ t ∈ Icc s T, ∀ μ : State,
    eval μ (f t) - eval μ (f s) = ∫ r in Ioc s t, eval μ (d r)

variable {T s t v a : ℝ} {f d : Surface}

lemma Curve.pow (h : Curve T f d) (ha : 0 ≤ a) : Regular T (power a f) := by
  obtain ⟨B,hB,hb⟩ := h.base.bound
  refine ⟨fun r hr => (h.base.space r hr).rpow_const (fun _ => .inr ha),
    fun y => (h.base.time y).rpow_const (fun _ _ => .inr ha),
    B^a,rpow_nonneg hB _,fun r hr y => ?_⟩
  rw [power,abs_of_nonneg (rpow_nonneg (h.nonneg _ hr y) _)]
  exact rpow_le_rpow (h.nonneg _ hr _) ((le_abs_self _).trans (hb r hr _)) ha

lemma Regular.eval_cont (h : Regular T f) (μ : State) :
    ContinuousOn (fun r => eval μ (f r)) (Icc 0 T) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact continuousOn_of_dominated (F := f) (bound := fun _ => B)
    (fun r hr => (h.space r hr).aestronglyMeasurable)
    (fun r hr => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb _ hr y)
    (integrable_const _) (ae_of_all _ h.time)

def spatial (q : ℝ → State) (f : Surface) : Signal := fun l _ r => eval (q r) (f l)
def temporal (q : ℝ → State) (v : ℝ) (d : Surface) : Signal :=
  fun _ b r => eval (q (min b v)) (d r)

variable {q : ℝ → State}

def Cad (q : ℝ → State) := IsCadlag (fun r => q (max r 0))

lemma Cad.mass (h : Cad q) {T : ℝ} : ∃ C ≥ 0, ∀ r ∈ Icc 0 T, SPDE.mass (q r) ≤ C := by
  have c := IsCadlag.continuous_comp h mass_cont
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact c
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun r hr => ?_⟩
  have e := hC _ ⟨r,hr,rfl⟩
  simp only [Function.comp_apply,max_eq_left hr.1,Real.norm_eq_abs,abs_of_nonneg (mass_nn _)] at e
  exact e.trans (le_max_left _ _)

lemma Cad.integrable (h : Cad q) {g : State → ℝ} (hg : Continuous g) (hs : 0 ≤ s) (t) :
    IntegrableOn (fun r => g (q r)) (Ioc s t) :=
  along (X := fun r (_ : Unit) => q r) (ω := ()) hg h hs t

lemma Regular.spatial_good (h : Regular T f) (hc : Cad q) : Good T (spatial q f) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact fun r hr _ _ => hc.integrable (eval_continuous (h.space _ hr) (hb _ hr)) le_rfl _

lemma Regular.temporal_good (h : Regular T f) (q : ℝ → State) (v : ℝ) :
    Good T (temporal q v f) :=
  fun _ _ _ _ => (h.eval_cont _).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma Regular.spatial_limit (h : Regular T f) (hc : Cad q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (v : ℝ) :
    Tendsto (fun n => block (spatial q f) n v s t) atTop
      (𝓝 (∫ r in Ioc (min s v) (min t v), eval (q r) (f r))) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨C,_,hC⟩ := hc.mass (T := T)
  refine (h.spatial_good hc).limit hs hst ht v (B := B*C) ?_ ?_
  · intro n r hr
    have hm := stopped_subset hr
    have h₁ := Icc_subset_Icc hs ht (cells n hm).1
    exact (bound_eval _ (hb _ h₁)).trans (mul_le_mul_of_nonneg_left
      (hC _ (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hm))) hB)
  · intro r hr
    have hm := stopped_subset hr
    exact ((h.eval_cont (q r)).mono (Icc_subset_Icc hs ht)
      r (Ioc_subset_Icc_self hm)).tendsto.comp (converges hm).1

lemma Regular.temporal_limit (h : Regular T d) (hc : Cad q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hv : 0 ≤ v) :
    Tendsto (fun n => block (temporal q v d) n T s t) atTop
      (𝓝 (∫ r in Ioc s t, eval (q (min r v)) (d r))) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨C,_,hC⟩ := hc.mass (T := T)
  suffices H : Tendsto (fun n => block (temporal q v d) n T s t) atTop
      (𝓝 (∫ r in Ioc (min s T) (min t T), eval (q (min r v)) (d r))) by
    rwa [min_eq_left ht,min_eq_left (hst.trans ht)] at H
  refine (h.temporal_good q v).limit hs hst ht T (B := B*C) ?_ ?_
  · intro n r hr
    have hm := stopped_subset hr
    have h₁ := Icc_subset_Icc hs ht (cells n hm).2
    have h₂ := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hm)
    exact (bound_eval _ (hb _ h₂)).trans (mul_le_mul_of_nonneg_left
      (hC _ ⟨le_min h₁.1 hv,(min_le_left _ _).trans h₁.2⟩) hB)
  intro r hr
  have hm := stopped_subset hr
  have h₂ := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hm)
  have hd := IsCadlag.continuous_comp hc (eval_continuous (h.space _ h₂) (hb _ h₂))
  have he := (isRightContinuous_iff_continuousWithinAt_Ici.mp hd.isRightContinuous (min r v))
  have he' : Tendsto (fun n => min (cell n s t r).2 v) atTop (𝓝[≥] (min r v)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((converges hm).2.mono_right nhdsWithin_le_nhds).min tendsto_const_nhds,
        .of_forall fun n => min_le_min_right _ (bounds n hm).2.2.1⟩
  have hw := he.tendsto.comp he'
  simp only [Function.comp_def,max_eq_left (le_min h₂.1 hv),
    max_eq_left (le_min (h₂.1.trans (bounds _ hm).2.2.1) hv)] at hw
  exact hw

end StableHeat.SPDE
