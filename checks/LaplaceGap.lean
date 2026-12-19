import StableHeat.Gain
import checks.Conditional

/-! The nonnegative Laplace-gap martingale used to sample the ordered pair in (4.5).
The tests use the full moving profile, including the terminal offset h. -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 


def score (a z T x s : ℝ) (μ η : State) :=
  (transform (cone a T x s) η - transform (cone a T x s) μ)/z

def G (X Y : Path Ω) (a z h t x s : ℝ) (ω : Ω) :=
  score a z (t+h) x s (X s ω) (Y s ω)

def start (μ η : State) (a z h t x : ℝ) := score a z (t+h) x 0 μ η

lemma score_eq (a z T x s μ η) :
    score a z T x s μ η =
      exp (-eval η (cone a T x s)) * (1-exp (-difference μ η (cone a T x s))) / z := by
  rw [score,transform,transform,difference,mul_sub,mul_one,← Real.exp_add]
  ring_nf

lemma score_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hz : 0 < z) (hs : s < T)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (x) :
    0 ≤ score a z T x s μ η ∧ z * score a z T x s μ η ≤ difference μ η (cone a T x s) := by
  have hf : Data (cone a T x s) := infinite_data ha (sub_pos.mpr hs) x
  have hd := nonneg ho hf
  have hq := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  rw [score_eq,mul_div_cancel₀ _ hz.ne']
  refine ⟨div_nonneg (mul_nonneg (exp_pos _).le hq) hz.le, ?_⟩
  refine (mul_le_of_le_one_left hq
    (exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn η hf.nn)))).trans ?_
  linarith only [Real.add_one_le_exp (-difference μ η (cone a T x s))]

lemma profile_event (B : Segment N μ X u 1) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) (hrT : r < T)
    (hA : MeasurableSet[ℱ s] A) (x) :
    (∫ ω in A, transform (cone a T x r) (X r ω) ∂P) =
      ∫ ω in A, transform (cone a T x s) (X s ω) ∂P := by
  have hd := sub_pos.mpr hrT
  rw [cone,cone,(B.shrink hr).laplace_set ha (infinite_data ha hd x) hs hsr hA,
    profile_step ha hd x (sub_nonneg.mpr hsr),show r-s+(T-r) = T-s by ring]

lemma profile_int (B : Segment N μ X u 1) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hst : s < T) (x) :
    Integrable (fun ω => transform (cone a T x s) (X s ω)) P := by
  have hf : Data (cone a T x s) := infinite_data ha (sub_pos.mpr hst) x
  exact (B.shrink hs₁).transform_integrable hs hf.meas hf.nn

omit [IsProbabilityMeasure P] in
lemma read (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (hh : 0 < h) (z x) :
    Measurable[ℱ s] (G X Y a z h t x s) := by
  have hf : Data (cone a (t+h) x s) := infinite_data H.ha (by linarith) x
  have hb := transform_meas hf.meas hf.nn
  exact ((hb.comp (H.low.adapted _ hs)).sub (hb.comp (H.high.adapted _ hs))).div_const _

lemma int (H : Twin N μ η X Y u u') (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) (hh : 0 < h) (z x) :
    Integrable (G X Y a z h t x s) P :=
  ((profile_int H.low H.ha hs (hst.trans ht) (by linarith : s < t+h) x).sub
    (profile_int H.high H.ha hs (hst.trans ht) (by linarith : s < t+h) x)).div_const z

omit [IsProbabilityMeasure P] in
lemma bounds (q : Share H z) (ht : t ≤ 1) (hh : 0 < h) (x) :
    ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 t, 0 ≤ G X Y a z h t x s ω ∧
      z * G X Y a z h t x s ω ≤ difference (X s ω) (Y s ω) (cone a (t+h) x s) := by
  filter_upwards [H.order] with ω hω
  intro s hs
  exact score_bounds H.ha q.positive (lt_add_of_le_of_pos hs.2 hh)
    (hω s (Icc_subset_Icc_right ht hs)) x

theorem martingale (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (ht : t ≤ 1) (hh : 0 < h) (hA : MeasurableSet[ℱ s] A) (z x) :
    (∫ ω in A, G X Y a z h t x r ω ∂P) = ∫ ω in A, G X Y a z h t x s ω ∂P := by
  have hr₁ := hrt.trans ht
  have hrT := lt_add_of_le_of_pos hrt hh
  have hsT := hsr.trans_lt hrT
  unfold G score
  rw [integral_div,integral_div,
    integral_sub (profile_int H.low H.ha (hs.trans hsr) hr₁ hrT x).integrableOn
      (profile_int H.high H.ha (hs.trans hsr) hr₁ hrT x).integrableOn,
    integral_sub (profile_int H.low H.ha hs (hsr.trans hr₁) hsT x).integrableOn
      (profile_int H.high H.ha hs (hsr.trans hr₁) hsT x).integrableOn,
    profile_event H.low H.ha hs hsr hr₁ hrT hA,profile_event H.high H.ha hs hsr hr₁ hrT hA]

lemma mean (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hh : 0 < h) (z x) :
    (∫ ω, G X Y a z h t x s ω ∂P) = start μ η a z h t x := by
  have he := martingale H (s := 0) le_rfl hs hst ht hh MeasurableSet.univ z x
  rw [Measure.restrict_univ] at he
  refine he.trans ((integral_congr_ae (g := fun _ => start μ η a z h t x) ?_).trans ?_)
  · filter_upwards [H.high.initial,H.low.initial] with ω hu hv
    simp only [G,start,hu,hv]
  · simp

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.martingale
#print axioms StableHeat.Growth.Laplace.mean

