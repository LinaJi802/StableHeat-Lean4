import StableHeat.Picard.Bound
import StableHeat.Cloud.Simple

/-! Expected activity on a bounded horizon and absence of explosions. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud
open scoped ENNReal
variable {a d T : ℝ} {μ : State}

def live (a d T : ℝ) (μ : State) (ω : World) :=
  {p : Mark | p.1 ∈ Ioc 0 T ∧ 0 < bill a d μ ω p}

lemma mlive (a d T μ) : MeasurableSet {q : World × Mark | q.2 ∈ live a d T μ q.1} :=
  (measurable_snd.fst measurableSet_Ioc).inter (measurableSet_lt
    (measurable_const (a := (0:ℝ≥0∞))) (mbill a d μ measurable_fst measurable_snd))

lemma heat_total (μ : State) {s} (hs : 0 < s) :
    (∫⁻ y, heat μ s y) = ENNReal.ofReal (mass μ) := by
  obtain ⟨hf,he⟩ := Physical.state_slice hs μ
  rw [← he,total,ofReal_integral_eq_lintegral_ofReal hf.int (ae_of_all _ hf.nn)]
  rfl

lemma rate_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) {s} (hs : 0 < s) (y) :
    (∫⁻ ω, ∫⁻ z, (if 0 < pay a d (limit a d μ) ω (s,y,z) then (1:ℝ≥0∞) else 0)
      ∂nu a ∂base a) ≤ ENNReal.ofReal (count a d)*heat μ s y := by
  have hv := mlimit a d μ
  have hh := control ha hd μ
  refine le_trans ?_ (mul_le_mul_right (hh s hs y) _)
  rw [average,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq
  refine lintegral_congr_ae ?_
  filter_upwards [hh.finite hs y hv] with ω hw
  refine Eq.trans ?_ (jump_count ha hd hw)
  rw [← lintegral_indicator_one (measurableSet_lt (measurable_const (a := (0:ℝ≥0∞)))
    (mjump a d measurable_id' (measurable_const (a := limit a d μ ω s y))))]
  refine lintegral_congr fun z => ?_
  by_cases hz : 0 < jump a d z (limit a d μ ω s y) <;> simp [pay,hz]

lemma count_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) :
    (∫⁻ ω, N ω (live a d T μ ω) ∂base a) ≤
      ENNReal.ofReal (count a d)*ENNReal.ofReal (mass μ)*ENNReal.ofReal T := by
  let f := fun (s y z : ℝ) (u : ℝ≥0∞) => if s ∈ Ioc 0 T ∧ 0 < jump a d z u then (1:ℝ≥0∞) else 0
  have hm : Measurable (fun q : Mark × ℝ≥0∞ => f q.1.1 q.1.2.1 q.1.2.2 q.2) :=
    Measurable.ite ((measurable_fst.fst measurableSet_Ioc).inter
      (measurableSet_lt (measurable_const (a := (0:ℝ≥0∞))) (mjump a d measurable_fst.snd.snd
        measurable_snd))) measurable_const measurable_const
  have he := insertion_mean (mlimit a d μ) (limit_before a d μ) (f := f) hm
  refine le_trans (le_of_eq (Eq.trans ?_ he)) ?_
  · refine lintegral_congr fun ω => ?_
    have h : MeasurableSet (live a d T μ ω) :=
      (measurable_const.prodMk measurable_id') (mlive a d T μ)
    rw [← lintegral_indicator_one h]
    refine lintegral_congr fun p => ?_
    dsimp only [f]
    by_cases hp : p ∈ live a d T μ ω
    · rw [indicator_of_mem hp,ite_eq_left (show p.1 ∈ Ioc 0 T ∧
        0 < jump a d p.2.2 (limit a d μ ω p.1 p.2.1) from hp)]
      rfl
    · rw [indicator_of_notMem hp,ite_eq_right (show ¬ (p.1 ∈ Ioc 0 T ∧
        0 < jump a d p.2.2 (limit a d μ ω p.1 p.2.1)) from hp)]
  · let c := ENNReal.ofReal (count a d)*ENNReal.ofReal (mass μ)
    have hi : (∫⁻ s in Ioi (0:ℝ), (Ioc 0 T).indicator (fun _ => c) s) = c*ENNReal.ofReal T := by
      rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self,setLIntegral_const,Real.volume_Ioc,sub_zero]
    refine le_trans ?_ hi.le
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs]
      refine le_trans ?_ (le_of_eq (show (∫⁻ y, ENNReal.ofReal (count a d)*heat μ s y) = c by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_total μ hs.1]))
      refine lintegral_mono fun y => ?_
      simp only [f,hs,true_and]
      exact rate_bound ha hd μ hs.1 y
    · simp only [f,hs,false_and,ite_false,lintegral_zero,indicator_of_notMem hs,le_refl]

lemma finite_activity (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) :
    ∀ᵐ ω ∂base a, N ω (live a d T μ ω) < ∞ := by
  refine ae_lt_top ?_ ((count_bound ha hd μ T).trans_lt (by finiteness)).ne
  let H := fun (ω : World) => (live a d T μ ω).indicator (fun _ => (1:ℝ≥0∞))
  have hh : Measurable (Function.uncurry H) := measurable_const.indicator (mlive a d T μ)
  convert mN measurable_id' hh using 1
  ext ω
  have h : MeasurableSet (live a d T μ ω) :=
    (measurable_const.prodMk measurable_id') (mlive a d T μ)
  exact (lintegral_indicator_one h).symm

end StableHeat.Cut
