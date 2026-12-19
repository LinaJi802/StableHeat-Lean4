import StableHeat.High.Local

/-! Lemma 2.11(ii). Integrate first in the probability variable at
fixed time and position. The resulting constants are uniform in the
smoothing parameters. -/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory SPDE Bands

lemma Budget.integrate {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [SFinite μ] [SFinite ν] {f : S × T → ℝ} {C : ℝ}
    (h : Budget (μ.prod ν) f C) : Budget ν (fun t => ∫ s, f (s,t) ∂μ) C := by
  have hn := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.nn)
  exact ⟨hn.mono fun _ ht => integral_nonneg_of_ae ht,h.int.integral_prod_right,
    (integral_prod_symm f h.int).symm.trans_le h.le⟩

namespace Jump.Tune
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a τ s h y C D : ℝ} {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def source (a h x : ℝ) (f g : ℝ → ℝ) :=
  if q.B ≤ A h x f g then ∫ y, heatTest h x y*dust a q.δ (f y+g y) else 0
def sourceₛ (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.source a h w.1 (localDensity u w) (localDensity v w)

lemma source_nn (a) (hh : 0 < h) {f g : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (x) : 0 ≤ q.source a h x f g := by
  rw [source]
  split
  · exact integral_nonneg fun _ => mul_nonneg (heat_pos hh _ _).le
      (dust_nn a q.dp.le (add_nonneg (hf _) (hg _)))
  · exact le_rfl

lemma msourceₛ {S : Type*} [MeasurableSpace S] {r : S → ℝ} {z : S → Site Ω}
    (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun s => q.sourceₛ a (r s) u v (z s)) := by
  have hd := (Geometric.mdensity hu hz.snd.fst hz.snd.snd).add
    (Geometric.mdensity hv hz.snd.fst hz.snd.snd)
  have hk : Measurable (fun p : S × ℝ => heatTest (r p.1) (z p.1).1 p.2) := by
    unfold heatTest Heat.K; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const (mA hu hv hz hr))
    ((hk.mul (mdust a q.δ hd)).stronglyMeasurable.integral_prod_right'.measurable) measurable_const

lemma source_at (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hC : 0 < C) (hD : 0 < D) (hs : 0 ≤ s) (hh : 0 < h) (he : h^γ a ≤ q.δ) (x)
    (hk : ∀ᵐ y, GoodAt P X Y u v a C D s y)
    (h₁ : ∀ᵐ ω ∂P, Represents (X s ω) (u s ω))
    (h₂ : ∀ᵐ ω ∂P, Represents (Y s ω) (v s ω)) :
    Budget P (fun ω => q.sourceₛ a h u v (x,s,ω)) (unitCost a C D*q.sourceScale a) := by
  have hm := q.test_meas hx hy hs hh x
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).prod P] q.testSource a h x s X Y u v :=
    ae_of_all _ fun _ => mul_nonneg (heat_pos hh _ _).le
      (screen_nn _ _ _ q.dp.le (add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _)))
  have hi := Budget.prod hm hn (q.localWeight_budget ha hC hD hh x)
    (hk.mono fun _ h' => q.local_bound ha hC hD hh he x h' hm)
  apply hi.integrate.transfer
  filter_upwards [h₁,h₂] with ω hu hv
  have heq := A_eval hu hv h x
  change A h x (u s ω) (v s ω) = amount X Y s h x ω at heq
  change (∫ y, q.testSource a h x s X Y u v (y,ω)) = q.source a h x (u s ω) (v s ω)
  by_cases hb : q.B ≤ amount X Y s h x ω <;> simp [source,heq,testSource,screen,hb,w]

theorem source_budget (θ : Measure ℝ) [IsFiniteMeasure θ] (T)
    (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ K > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
      Budget (zone θ P τ T) (q.sourceₛ a h u v) (K*q.sourceScale a) := by
  obtain ⟨C,hC,D,hD,hk⟩ := good_times hx hy ha hτ T
  have hp := unitCost_pos ha hC hD
  refine ⟨_,enlarged_pos θ τ T hp,fun t h hh he => ?_⟩
  apply Budget.bigger _ (enlarged_le θ τ T _ (t.sourceScale_pos a).le)
  refine on_zone θ (t.msourceₛ a hx.predictable hy.predictable measurable_id' measurable_const)
    (fun w => t.source_nn a hh (hx.nonneg _ _) (hy.nonneg _ _) _)
    (mul_pos hp (t.sourceScale_pos _)).le ?_
  intro x
  filter_upwards [hk,Measure.ae_ae_of_ae_prod (time_slices hx hτ.le T),
    Measure.ae_ae_of_ae_prod (time_slices hy hτ.le T),ae_restrict_mem measurableSet_Ioc]
    with r hr hu hv ht
  exact t.source_at hx hy ha hC hD (hτ.le.trans ht.1.le) hh he x hr hu hv

end Jump.Tune
end StableHeat
