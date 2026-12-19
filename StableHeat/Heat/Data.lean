import StableHeat.Heat.Solve

/-! Bounded initial data, including continuity with respect to translations. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology

structure Data (f : ℝ → ℝ) : Prop extends BB f where
  nn : ∀ x, 0 ≤ f x

variable {f g : ℝ → ℝ} {a t B : ℝ}

lemma functionV_nonpos (ht : t ≤ 0) : functionV a f t = f := by
  ext x
  simp [functionV,V,not_lt.mpr ht,datum]

lemma P_nonpos (ht : t ≤ 0) : P t f = f := by
  ext x
  simp [P,sqrt_eq_zero_of_nonpos ht]

lemma P_time (h : BB f) (hc : Continuous f) (x) : Continuous (fun t => P t f x) := by
  obtain ⟨C,hC⟩ := h.bound
  exact continuous_of_dominated (F := fun t y => f (x + √t*y)) (bound := fun _ => C)
    (fun t => (h.integral t x).aestronglyMeasurable)
    (fun t => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hC _)
    (integrable_const _) (ae_of_all _ fun _ => hc.comp (by fun_prop))

lemma P_translate (f : ℝ → ℝ) (z t x) : P t (fun y => f (z+y)) x = P t f (z+x) := by
  simp only [P,add_assoc]

namespace Data

lemma mild (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) : Mild a (datum f) (functionV a f) :=
  V_mild ha (Free.of_function h.toBB h.nn)

lemma sol (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) : Data (functionV a f t) := by
  rcases lt_or_ge 0 t with ht | ht
  · exact ⟨(h.mild ha).within.bb (Free.of_function h.toBB h.nn) ht,(h.mild ha).nn t ht⟩
  · rwa [functionV_nonpos ht]

lemma le (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (t x : ℝ) : functionV a f t x ≤ P t f x := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (h.mild ha).within.le _ ht _
  · rw [functionV_nonpos ht,P_nonpos ht]

lemma estimate (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ x, |f x| ≤ B) (t x : ℝ) :
    |functionV a f t x| ≤ B := by
  rw [abs_of_nonneg ((h.sol ha t).nn _)]
  exact (h.le ha _ _).trans ((le_abs_self _).trans (P_bound hb _ _))

lemma eqn (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (t x) :
    functionV a f t x = P t f x - ∫ r in Ioc 0 t, P (t-r) (fun y => functionV a f r y ^ a) x := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (h.mild ha).standard ht _
  · simp [functionV_nonpos ht,P_nonpos ht,Ioc_eq_empty_of_le ht]

lemma translation (h : Data f) (z) : Data (fun y => f (z+y)) := by
  obtain ⟨B,hb⟩ := h.bound
  exact ⟨⟨h.meas.comp (measurable_const.add measurable_id),B,fun _ => hb _⟩,fun _ => h.nn _⟩

lemma translate (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (z t x : ℝ) :
    functionV a (fun y => f (z+y)) t x = functionV a f t (z+x) := by
  rcases lt_or_ge 0 t with ht | ht
  · have hu := h.mild ha
    have d := h.translation z
    refine congrFun (unique (v := fun s y => functionV a f s (z+y)) ha
      (Free.of_function d.toBB d.nn) (d.mild ha) ?_ ht) _
    apply Mild.of_standard
    · exact hu.meas.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
    · exact fun s hs _ => hu.nn _ hs _
    intro s hs y
    rw [hu.standard hs,datum,datum,P_translate]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ =>
      (P_translate (fun y => functionV a f r y ^ a) z (s-r) y).symm
  · rw [functionV_nonpos ht,functionV_nonpos ht]

lemma distance (h : Data f) (k : Data g) (ha : a ∈ Ioo (1:ℝ) 2) (t x : ℝ) :
    |functionV a f t x - functionV a g t x| ≤ P t (fun y => |f y-g y|) x := by
  rcases lt_or_ge 0 t with ht | ht
  · have hp {w : ℝ → ℝ} (hw : BB w) : BB (fun x => max (w x) 0) := by
      obtain ⟨C,hc⟩ := hw.bound
      exact BB.of_nonneg (hw.meas.max measurable_const) (fun x => le_max_right _ _)
        (C := C) (fun x => max_le ((le_abs_self _).trans (hc _)) ((abs_nonneg _).trans (hc x)))
    have hb := (h.toBB.sub k.toBB).norm
    rw [abs_le']
    refine ⟨(le_max_left _ 0).trans ((function_comparison ha h.toBB k.toBB h.nn k.nn ht x).trans
      (P_mono (hp (h.toBB.sub k.toBB)) hb (fun _ => max_le (le_abs_self _) (abs_nonneg _)) t x)),?_⟩
    rw [neg_sub]
    exact (le_max_left _ 0).trans ((function_comparison ha k.toBB h.toBB k.nn h.nn ht x).trans
      (P_mono (hp (k.toBB.sub h.toBB)) hb (fun y => by
        rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)) t x))
  · rw [functionV_nonpos ht,functionV_nonpos ht,P_nonpos ht]

lemma continuous_space (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (hc : Continuous f) (t : ℝ) :
    Continuous (functionV a f t) := by
  obtain ⟨B,hb⟩ := h.bound
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  let A := fun z => P t (fun y => |f (z+y)-f (x+y)|) 0
  have hA : ContinuousAt A x := by
    refine continuousAt_of_dominated (F := fun z y => |f (z+(0+√t*y))-f (x+(0+√t*y))|)
      (bound := fun _ => B+B) (.of_forall fun z =>
        (((h.translation z).toBB.sub (h.translation x).toBB).norm.integral t 0).aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun _ => ?_) (integrable_const _)
      (ae_of_all _ fun _ => by fun_prop)
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have h0 : A x = 0 := by simp [A]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h0 ▸ hA.tendsto : Tendsto A (𝓝 x) (𝓝 0)) (fun _ => dist_nonneg) (fun z => ?_)
  simpa only [Real.dist_eq,h.translate ha,add_zero] using
    (h.translation z).distance (h.translation x) ha t 0

lemma continuous_time (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (hc : Continuous f) (x : ℝ) :
    Continuous (fun t => functionV a f t x) := by
  obtain ⟨B,hb⟩ := h.bound
  have hb' := (abs_nonneg _).trans (hb 0)
  have ha' := (zero_lt_one.trans ha.1).le
  let F := fun r y => functionV a f r y ^ a
  have hF : Measurable (Function.uncurry F) := (h.mild ha).meas.pow_const _
  let G := fun t => (Ioc 0 t).indicator (fun r => P (t-r) (F r) x)
  have hg (t) : Measurable (G t) :=
    (param_P (measurable_const.sub measurable_id) measurable_const hF).indicator measurableSet_Ioc
  have he : (fun t => functionV a f t x) = fun t => P t f x - ∫ r, G t r := by
    ext t
    rw [h.eqn ha]
    simp only [G,integral_indicator measurableSet_Ioc,F]
  rw [he]
  refine (P_time h.toBB hc x).sub (continuous_iff_continuousAt.mpr fun t => ?_)
  refine continuousAt_of_dominated (F := G) (bound := (Ioc (0:ℝ) (t+1)).indicator (fun _ => B^a))
    (.of_forall fun s => (hg s).aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const ?_)) ?_
  · filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with s hs
    refine ae_of_all _ fun r => ?_
    by_cases hr : r ∈ Ioc 0 s
    · unfold G
      rw [indicator_of_mem hr,indicator_of_mem (Ioc_subset_Ioc_right hs.le hr),Real.norm_eq_abs]
      refine P_bound (fun y => ?_) _ _
      have hn := (h.sol ha r).nn y
      unfold F
      rw [abs_of_nonneg (rpow_nonneg hn a)]
      exact rpow_le_rpow hn ((le_abs_self _).trans (h.estimate ha hb _ _)) ha'
    · unfold G
      rw [indicator_of_notMem hr,norm_zero]
      exact indicator_nonneg (fun _ _ => rpow_nonneg hb' _) _
  · exact measure_Ioc_lt_top.ne
  · have he' : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff]
    filter_upwards [he'] with r hr
    by_cases hrt : r ∈ Ioc 0 t
    · have ht := lt_of_le_of_ne hrt.2 hr
      refine ((P_time ((h.sol ha r).toBB.pow ha' (h.sol ha r).nn)
        ((h.continuous_space ha hc r).rpow_const (fun _ => .inr ha')) x).comp
          (continuous_id.sub (continuous_const (y := r)))).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs
      exact indicator_of_mem (show r ∈ Ioc 0 s from ⟨hrt.1,hs.le⟩) _
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      by_cases hp : 0 < r
      · have htr : t < r := lt_of_not_ge fun hle => hrt ⟨hp,hle⟩
        filter_upwards [gt_mem_nhds htr] with s hs
        exact indicator_of_notMem (show r ∉ Ioc 0 s from fun h' => hs.not_ge h'.2) _
      · exact .of_forall fun s => indicator_of_notMem
          (show r ∉ Ioc 0 s from fun h' => hp h'.1) _

end Data
end StableHeat.Heat
