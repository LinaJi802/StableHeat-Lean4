import StableHeat.Transfer.Couple

/-! Weighted transfer of any sequence of measurable events. Only a one-sided Fatou estimate is needed. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


open Loeb
variable {E : ℕ → Set World} {u v : ℕ → State} {D w : ℕ → ℝ}

lemma Couple.prob_bound (H : Couple a d μ ν m) (hA : MeasurableSet A)
    (he : (biased a d μ ν m).real A ≤ c) :
    Budget (base a) (fun ω => A.indicator (fun _ => (1:ℝ)) ω * (excess a d μ ν 1 ω / m)) c := by
  have hj := (H.int zero_le_one).div_const m
  rw [H.weight hA,← integral_indicator hA] at he
  have hd : Budget (base a) (A.indicator (fun ω => excess a d μ ν 1 ω / m)) c :=
    ⟨by
      filter_upwards [H.ratio_nn] with ω hw
      by_cases h : ω ∈ A <;> simp [h,hw],hj.indicator hA,he⟩
  exact hd.transfer (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h])

lemma track_ratio (R : Joint.Run a μ D) (S : Joint.Run a ν D)
    (hu : Tendsto u atTop (𝓝 μ)) (hv : Tendsto v atTop (𝓝 ν))
    (hw : Tendsto w atTop (𝓝 m)) (hm : 0 < m) :
    Tracks (base a) (fun n ω => excess a (D n) (u n) (v n) 1 ω / w n)
      (fun y => capital R.X S.X 1 y / m) := by
  have hh := (R.varying hu zero_le_one).sub (S.varying hv zero_le_one)
  filter_upwards [hh] with y hy
  exact hy.div (hw.mono_left finer) hm.ne'

lemma event_bound (R : Joint.Run a μ D) (S : Joint.Run a ν D)
    (hu : Tendsto u atTop (𝓝 μ)) (hv : Tendsto v atTop (𝓝 ν)) (hw : Tendsto w atTop (𝓝 m))
    (hm : 0 < m) (hc : ∀ n, Couple a (D n) (u n) (v n) (w n))
    (he : ∀ n, MeasurableSet (E n))
    (hb : ∀ n, (biased a (D n) (u n) (v n) (w n)).real (E n) ≤ c) :
    Budget (Joint.dist a) (fun y => (ev E).indicator (fun _ => (1:ℝ)) y *
      (capital R.X S.X 1 y / m)) c := by
  have ht := (Tracks.event_indicator (base a) E 1).mul (track_ratio R S hu hv hw hm)
  have hy : Measurable (capital R.X S.X 1) :=
    (mass_meas.comp (R.meas zero_le_one)).sub (mass_meas.comp (S.meas zero_le_one))
  exact ht.fatou (fun n => (measurable_const.indicator (he n)).mul
    ((mexcess ..).div_const _)) ((measurable_const.indicator (mev he)).mul
      (hy.div_const _)) (.of_forall fun n => (hc n).prob_bound (he n) (hb n))

lemma limit_weight (R : Joint.Run a μ D) (S : Joint.Run a ν D)
    (H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field) (q : Share H m)
    {B : Set Joint.Space} (hB : MeasurableSet B) :
    (shifted (Joint.Q a) R.state S.state m).real (Joint.back a ⁻¹' B) =
      ∫ y, B.indicator (fun _ => (1:ℝ)) y * (capital R.X S.X 1 y / m) ∂Joint.dist a := by
  have hj : MeasurePreserving (Joint.back a) (Joint.Q a) (Joint.dist a) :=
    Poisson.completion_preserves _
  have hy : Measurable (capital R.X S.X 1) :=
    (mass_meas.comp (R.meas zero_le_one)).sub (mass_meas.comp (S.meas zero_le_one))
  have hi := (H.cap_int (t := 1) ⟨zero_le_one,le_rfl⟩).div_const m
  have hn := q.density ⟨zero_le_one,le_rfl⟩
  rw [measureReal_def,shifted,bias,withDensity_apply _ (hj.measurable hB),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn)),
    ← integral_indicator (hj.measurable hB)]
  have hm := ((measurable_const (a := (1:ℝ))).indicator hB).mul (hy.div_const m)
  refine Eq.trans ?_ ((integral_map hj.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hj.map_eq]; rfl))
  apply integral_congr_ae
  filter_upwards [R.version zero_le_one,S.version zero_le_one] with y hy hz
  by_cases h : Joint.back a y ∈ B <;> simp [h,capital,hy,hz]

end StableHeat.Cut
