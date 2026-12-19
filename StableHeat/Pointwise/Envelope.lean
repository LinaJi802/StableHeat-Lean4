import StableHeat.Balance.Physical
import StableHeat.Tight.Point

/-! An integrable upper bound independent of heat time in a neighbourhood of a positive time. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}


def ceilingCost (a b C : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  cost b ((C*(root a (f p.1)+root a (g p.1)))*p.2)

lemma ceilingCost_int (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ C)
    (hf : Slice f) (hg : Slice g) :
    Integrable (ceilingCost a b C f g) (Geometric.spatial a) := by
  let R := 16*C^a*2^a*b^(1-a)
  have hr : 0 ≤ R := by unfold R; positivity
  have hm : Measurable (ceilingCost a b C f g) := by
    have := hf.meas
    have := hg.meas
    unfold ceilingCost cost root
    fun_prop
  have ht : Budget volume (fun y => f y + g y) (SPDE.total f + SPDE.total g) :=
    ⟨ae_of_all _ fun y => add_nonneg (hf.nn _) (hg.nn _),hf.int.add hg.int,
      (integral_add hf.int hg.int).le⟩
  have hp y := mul_nonneg hc (add_nonneg (root_nonneg a (hf.nn y)) (root_nonneg a (hg.nn y)))
  have hn : 0 ≤ᵐ[Geometric.spatial a] ceilingCost a b C f g := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hl
    exact cost_nn hb.le (mul_nonneg (hp _) hl.le)
  refine (Budget.prod hm hn (ht.scale hr) (ae_of_all _ fun y => ?_)).int
  refine (cost_budget ha hb (hp y)).bigger ?_
  rw [mul_rpow hc (add_nonneg (root_nonneg a (hf.nn y)) (root_nonneg a (hg.nn y)))]
  unfold R
  linarith only [mul_le_mul_of_nonneg_left (plus_le ha.1 (hf.nn y) (hg.nn y))
    (by positivity : 0 ≤ 16*C^a*b^(1-a))]

lemma charge_envelope {l : ℝ} (hh : 0 < h) (hf : Slice f) (hg : Slice g) (hl : 0 ≤ l)
    (hb : 0 < b) (hw : b ≤ q.σ (A h x f g)) (hc : heatTest h x y ≤ C) :
    |q.charge a h x f g (y,l)| ≤ 5*ceilingCost a b C f g (y,l) := by
  have he : |minus a h x f g y*l| ≤ plus a h x f g y*l := by
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (abs_minus a hh hf hg x y) hl
  have hi := q.rem_cost (D h x f g) (A_nn hh hf.nn hg.nn x) hb hw he
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (add_nonneg (root_nonneg a (hf.nn y)) (root_nonneg a (hg.nn y)))) hl
  exact min_le_min (div_le_div_of_nonneg_right (pow_le_pow_left₀
    ((abs_nonneg _).trans he) hp 2) hb.le) hp

lemma av_time (hf : Slice f) (hh : 0 < h) (x) : ContinuousAt (fun r => av r x f) h := by
  have hp : 0 < h/2 := by linarith
  refine continuousAt_of_dominated (F := fun r y => f y*heatTest r x y)
    (bound := fun y => f y * (Form.Z / √(h/2))) ?_ ?_ (hf.int.mul_const _) (ae_of_all _ fun y => ?_)
  · exact Eventually.of_forall fun r => (hf.meas.mul
      (show Measurable (heatTest r x) by unfold heatTest Heat.K; fun_prop)).aestronglyMeasurable
  · filter_upwards [le_mem_nhds (show h/2 < h by linarith)] with r hr
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nn y)]
      exact mul_le_mul_of_nonneg_left (heat_cap hp hr _ _) (hf.nn _)
  · unfold heatTest Heat.K
    have he := (sqrt_pos_of_pos hh).ne'
    fun_prop (disch := positivity)

end StableHeat.Physical

