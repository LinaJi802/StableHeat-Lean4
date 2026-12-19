import StableHeat.High.Inputs

/-! Estimating the source at a single pair of positions. The two heat
kernels at h and 2h both have unit integral. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a τ s h y C D : ℝ} {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma kernel_budget (hh : 0 < h) (x) : Budget volume (heatTest h x) 1 :=
  ⟨ae_of_all _ fun _ => (heat_pos hh _ _).le,Heat.K_integrable hh x,(Heat.K_mass hh _).le⟩

def unitCost (a C D : ℝ) := √6 * lowerCost a C + upperCost a D

lemma unitCost_pos (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) (hD : 0 < D) :
    0 < unitCost a C D := add_pos (mul_pos (by positivity) (lowerCost_pos ha hC)) (upperCost_pos ha hD)

namespace Tune
variable (q : Tune)

def sourceScale (a : ℝ) := q.δ^a * q.B^tailExp a
def localWeight (a C D h x y : ℝ) :=
  q.sourceScale a*(√6*lowerCost a C * heatTest (2*h) x y + upperCost a D * heatTest h x y)
def testSource (a h x s : ℝ) (X Y : Path Ω) (u v : Density Ω) (z : ℝ × Ω) :=
  heatTest h x z.1 * screen a q.δ q.B (amount X Y s h x z.2) (w u v s z.1 z.2)

lemma sourceScale_pos (a) : 0 < q.sourceScale a := mul_pos (rpow_pos_of_pos q.dp _) (rpow_pos_of_pos q.B_pos _)

lemma local_algebra (a C D h x y) :
    (√6 * heatTest (2*h) x y/q.B) * (lowerCost a C*q.δ^a*q.B^sourceExp a)
    + heatTest h x y*q.δ^a*(upperCost a D*q.B^tailExp a) = q.localWeight a C D h x y := by
  rw [show sourceExp a = tailExp a+1 by unfold sourceExp tailExp; ring,rpow_add_one q.B_pos.ne',
    localWeight,sourceScale]
  have hp := q.B_pos
  field_simp

lemma localWeight_budget (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) (hD : 0 < D)
    (hh : 0 < h) (x) : Budget volume (q.localWeight a C D h x) (unitCost a C D*q.sourceScale a) := by
  have hu := (kernel_budget (by positivity : 0 < 2*h) x).scale
    (mul_nonneg (sqrt_nonneg 6) (lowerCost_pos ha hC).le)
  have hv := (kernel_budget hh x).scale (upperCost_pos ha hD).le
  exact ((hu.add hv).scale (q.sourceScale_pos a).le).bigger (le_of_eq (by unfold unitCost; ring))

omit [IsProbabilityMeasure P] in
lemma test_meas (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s) (hh : 0 < h) (x) :
    Measurable (q.testSource a h x s X Y u v) := by
  have hm : Measurable (fun p : ℝ × Ω => w u v s p.1 p.2) :=
    (hx.predictable.meas.add hy.predictable.meas).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have he : Measurable (amount X Y s h x) :=
    (heat_meas hx hs hh x).add (heat_meas hy hs hh x)
  exact ((heatTest_data hh x).meas.comp measurable_fst).mul
    (Measurable.ite (measurableSet_le measurable_const (he.comp measurable_snd))
      (mdust a q.δ hm) measurable_const)

lemma local_bound (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) (hD : 0 < D)
    (hh : 0 < h) (he : h^γ a ≤ q.δ) (x : ℝ) (hy : GoodAt P X Y u v a C D s y)
    (hm : Measurable (q.testSource a h x s X Y u v)) :
    Budget P (fun ω => q.testSource a h x s X Y u v (y,ω)) (q.localWeight a C D h x y) := by
  have hp : 0 < 3*h := by positivity
  have hu := lower_dust ha q.dp q.dB hC hy.meas hy.nn (hy.hm h hh)
    (amount_nn _ _ _ hp _) (fun t ht => hy.joint h hh t (he.trans ht))
  have hv := upper_dust ha q.B_pos hD hy.meas hy.small
  have hk := heat_pos hh x y
  have hl : 0 ≤ √6*heatTest (2*h) x y :=
    mul_nonneg (sqrt_nonneg _) (heat_pos (by positivity) _ _).le
  have hh' := (hu.scale (div_nonneg hl q.B_pos.le)).add
    (hv.scale (mul_nonneg hk.le (rpow_nonneg q.dp.le a)))
  exact (hh'.bigger (q.local_algebra _ _ _ _ _ _).le).mono
    (hm.comp (show Measurable fun ω : Ω => (y,ω) by fun_prop))
    (ae_of_all _ fun _ => mul_nonneg hk.le (screen_nn a _ _ q.dp.le (hy.nn _)))
    (ae_of_all _ fun ω => screen_bound ha.1 q.dp q.dB hk.le hl (amount_nn _ _ _ hp y ω)
      (hy.nn ω) (amount_pair X Y s hh x y ω))

end Tune
end StableHeat.Jump
