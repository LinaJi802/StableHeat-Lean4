import StableHeat.Picard.Compensation

/-! An exact deterministic heat majorant proves nonexplosion,
independently of the size of the killing rate. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud
open scoped ENNReal
variable {a d t : ℝ} {μ : State} {V : Values}

def space (a d t x s y : ℝ) := carry a d t x (s,y,0)

lemma mspace (a d t x) : Measurable (Function.uncurry (space a d t x)) :=
  mcarry _ _ measurable_const measurable_const (measurable_fst.prodMk
    (measurable_snd.prodMk measurable_const))

lemma seed_identity (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) (x) :
    seed a d μ t x + (∫⁻ s in Ioi (0:ℝ), ∫⁻ y,
      space a d t x s y*(ENNReal.ofReal (kill a d)*heat μ s y) ∂volume ∂volume) = heat μ t x := by
  let f := fun s => survival a d (t-s)*ENNReal.ofReal (kill a d)
  have he {s : ℝ} (hs : s ∈ Ioi (0:ℝ)) : (∫⁻ y,
      space a d t x s y*(ENNReal.ofReal (kill a d)*heat μ s y)) =
      (Iio t).indicator (fun s => f s*heat μ t x) s := by
    change 0 < s at hs
    rcases lt_or_ge s t with h|h
    · rw [indicator_of_mem (show s ∈ Iio t from h)]
      have hi : Measurable (fun y => ENNReal.ofReal (heatTest (t-s) x y)*heat μ s y) :=
        ((heatTest_data (sub_pos.mpr h) x).meas.ennreal_ofReal).mul
          (mheat μ measurable_const measurable_id')
      rw [← heat_compose μ hs h x,← lintegral_const_mul _ hi]
      refine lintegral_congr fun y => ?_
      simp only [space,carry,hs,h,and_self,ite_true,f]
      ring
    · simp [space,carry,h.not_gt]
  rw [setLIntegral_congr_fun (f := fun s => ∫⁻ y,
      space a d t x s y*(ENNReal.ofReal (kill a d)*heat μ s y))
    (g := (Iio t).indicator (fun s => f s*heat μ t x)) (measurableSet_Ioi (a := 0))
    (fun s hs => he hs),lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio,lintegral_mul_const'
      _ f (show heat μ t x ≠ ∞ from ENNReal.ofReal_ne_top),
    seed,ite_eq_left ht,← add_mul]
  exact (congrArg (· * heat μ t x) (clock ha hd ht.le)).trans (one_mul _)

lemma average_action (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : Borel V) (hb : Before a V)
    (hc : Controlled a μ V) (t x) :
    average a (action a d μ V) t x =
      seed a d μ t x + (∫⁻ s in Ioi (0:ℝ), ∫⁻ y,
        space a d t x s y*(ENNReal.ofReal (kill a d)*average a V s y) ∂volume ∂volume) := by
  conv_lhs => unfold average action
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact congrArg (_ + ·) (source_mean ha hd hv hb hc (mspace a d t x))

lemma control_iter (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) :
    Controlled a μ (iterate a d μ n) := by
  induction n with
  | zero =>
    intro t ht x
    simp [average,iterate]
  | succ n ih =>
    intro t ht x
    rw [iterate,average_action ha hd (miter ..) (iter_before a d μ n) ih]
    refine le_trans ?_ (seed_identity ha hd μ ht x).le
    refine add_le_add le_rfl (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact lintegral_mono fun y => mul_le_mul_right (mul_le_mul_right (ih s hs y) _) _

theorem control (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    Controlled a μ (limit a d μ) := by
  intro t ht x
  unfold average limit
  rw [lintegral_iSup (f := fun n ω => iterate a d μ n ω t x)
    (fun n => (miter ..).comp measurable_id' measurable_const measurable_const)
    (fun i j hij ω => iter_mono (zero_lt_one.trans ha.1) d μ hij ω t x)]
  exact iSup_le fun n => control_iter ha hd μ n t ht x

end StableHeat.Cut
