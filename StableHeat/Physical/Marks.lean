import StableHeat.Physical.Removal

/-! The majorant for removal of the offset is integrated in the mark
variables before integrating in time. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {a h b x U : ℝ} {f g : ℝ → ℝ}

def toll (a h x : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  cost (q.σ (A h x f g)) (plus a h x f g p.1 * p.2)

lemma toll_meas {S : Type*} [MeasurableSpace S] {r : S → ℝ} {f g : S → ℝ → ℝ} {z : S → ℝ × ℝ}
    (a x) (hr : Measurable r) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hz : Measurable z) :
    Measurable (fun s => toll q a (r s) x (f s) (g s) (z s)) := by
  have ha : Measurable (fun s => A (r s) x (f s) (g s)) :=
    (mav hf measurable_const hr).add (mav hg measurable_const hr)
  have hh : Measurable (fun s => q.σ (A (r s) x (f s) (g s))) := by unfold Tune.σ; fun_prop
  have hp := (mplus a hr (x := fun _ => x) measurable_const hf hg hz.fst).mul hz.snd
  exact ((hp.pow_const (2:ℕ)).div hh).min hp

lemma mark_budget (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    Budget (nu a) (fun z => cost b (x*z)) (16*x^a*b^(1-a)) := by
  rcases hb.eq_or_lt with rfl|hp
  · have hz : Budget (nu a) (fun z => (0:ℝ)) 0 :=
      ⟨ae_of_all _ fun _ => le_rfl,integrable_zero _ _ _,by simp⟩
    refine (hz.bigger (by positivity)).transfer ?_
    filter_upwards [Levy.ae_pos a] with z h
    simp [cost,min_eq_left (mul_nonneg hx h.le)]
  · exact cost_budget ha hp hx

lemma toll_budget (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget (Geometric.spatial a) (toll q a h x f g)
      (64 * Both.cap a * heatPow a h * (q.σ (A h x f g)^(1-a)*A h x f g)) := by
  have hw := q.σ_nn (A_nn hh hf.nn hg.nn x)
  have ht := (weight_budget ha.1 hh hf hg x).scale (by positivity : 0 ≤ 64*q.σ (A h x f g)^(1-a))
  have hm : Measurable (toll q a h x f g) :=
    toll_meas q a x measurable_const (Geometric.mconst hf.meas) (Geometric.mconst hg.meas) measurable_id'
  have hn : 0 ≤ᵐ[Geometric.spatial a] toll q a h x f g := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp
    exact cost_nn hw (mul_nonneg (plus_nn _ hh hf hg _ _) hp.le)
  refine (Budget.prod hm hn ht (ae_of_all _ fun y => ?_)).bigger (by ring_nf; exact le_rfl)
  refine (mark_budget ha hw (plus_nn a hh hf hg x y)).bigger ?_
  linarith only [mul_le_mul_of_nonneg_right (plus_power ha hh hf hg x y) (rpow_nonneg hw (1-a))]

lemma no_impact (ha : 0 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    ∀ᵐ p ∂Geometric.spatial a, A h x f g = 0 → plus a h x f g p.1*p.2 = 0 := by
  by_cases hu : A h x f g = 0
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (A_zero hh hf hg hu)] with p hp
    simp [plus,Dynkin.root,hp.1,hp.2,zero_rpow (by positivity : a⁻¹ ≠ 0)]
  · exact ae_of_all _ fun _ h => (hu h).elim

def cutoffCost (a : ℝ) := (2*q.L)^(a-1)*q.B^(2-a)
lemma cutoffCost_pos (a) : 0 < cutoffCost q a := by
  have := q.L_pos
  have := q.B_pos
  unfold cutoffCost; positivity
lemma width_linear (ha : a ∈ Ioo (1:ℝ) 2) (hu : 0 ≤ U) :
    q.σ U^(1-a)*U ≤ cutoffCost q a + (q.δ/2)^(1-a)*U := by
  have := q.L_pos
  exact (q.width_bound ha hu).trans (add_le_add (mul_le_mul_of_nonneg_left
    (low_le (sub_nonneg.mpr ha.2.le) q.B_pos.le _) (by positivity)) le_rfl)

end StableHeat.Physical
