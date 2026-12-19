import StableHeat.High.Bridge
import StableHeat.Density.Small

/-! Both marginal estimates hold at almost every pair of time and
spatial position. The subsequent bounds use the same exceptional set
for all positive truncation levels. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a τ s h y C D : ℝ} {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def w (u v : Density Ω) (s y : ℝ) (ω : Ω) := u s ω y+v s ω y

structure GoodAt (P : Measure Ω) (X Y : Path Ω) (u v : Density Ω) (a C D s y : ℝ) : Prop where
  meas : Measurable (w u v s y)
  nn : ∀ ω, 0 ≤ w u v s y ω
  small : ∀ t > 0, P.real {ω | 0 < w u v s y ω ∧ w u v s y ω ≤ t} ≤ D*t^Qr a
  joint : ∀ h > 0, ∀ t ≥ h^γ a, Budget P
    (fun ω => below t (w u v s y ω) (amount X Y s (3*h) y ω)) (C*t^(1+Qr a))
  hm : ∀ h > 0, Measurable (amount X Y s (3*h) y)

lemma sum_small {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (t) :
    P.real {ω | 0 < f ω + g ω ∧ f ω + g ω ≤ t} ≤
    P.real {ω | 0 < f ω ∧ f ω ≤ t} + P.real {ω | 0 < g ω ∧ g ω ≤ t} := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro ω ⟨h₁,h₂⟩
  rcases (hf ω).eq_or_lt with he|he
  · exact .inr ⟨by linarith,by linarith⟩
  · exact .inl ⟨he,by linarith [hg ω]⟩

theorem good_at (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∃ D > 0, ∀ᵐ p ∂spacetime, τ ≤ p.1 → GoodAt P X Y u v a C D p.1 p.2 := by
  have h3 : (0:ℝ) < 3 := by norm_num
  obtain ⟨C,hC,hc⟩ := hx.joint ha h3 0 hτ
  obtain ⟨B,hB,hb⟩ := hy.joint ha h3 0 hτ
  obtain ⟨D,hD,hd⟩ := hx.small_density ha hτ
  obtain ⟨R,hR,hr⟩ := hy.small_density ha hτ
  refine ⟨_,mul_pos (exp_pos 1) (add_pos hC hB),_,add_pos hD hR,?_⟩
  filter_upwards [hd,hr,hx.density_point,hy.density_point] with p h₁ h₂ hu hv hs
  have hm : Measurable (w u v p.1 p.2) :=
    (hx.predictable.sample _ _).add (hy.predictable.sample _ _)
  have hk (h : ℝ) (hh : 0 < h) : Measurable (amount X Y p.1 (3*h) p.2) :=
    (heat_meas hx (hτ.le.trans hs) (mul_pos h3 hh) _).add
      (heat_meas hy (hτ.le.trans hs) (mul_pos h3 hh) _)
  refine ⟨hm,fun ω => add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _),fun t ht => ?_,
    fun h hh t ht => ?_,hk⟩
  · rw [add_mul]
    exact (sum_small (f := fun ω => u p.1 ω p.2) (g := fun ω => v p.1 ω p.2)
      (fun _ => hx.nonneg _ _ _) (fun _ => hy.nonneg _ _ _) _).trans
        (add_le_add (h₁ hs t ht) (h₂ hs t ht))
  · have he := tilt_estimate h3 hh ((rpow_pos_of_pos hh _).trans_le ht) p.2
      (below_meas hm (hk _ hh) _) (fun _ => hx.nonneg _ _ _) (fun _ => hy.nonneg _ _ _)
      ((hc _ hs h hh t ht p.2 p.2 (by simp)).2 hu)
      ((hb _ hs h hh t ht p.2 p.2 (by simp)).2 hv)
    exact ⟨ae_of_all _ fun _ => below_nn _ _ (amount_nn _ _ _ (mul_pos h3 hh) _ _),he.1,he.2⟩

lemma good_times (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T) :
    ∃ C > 0, ∃ D > 0, ∀ᵐ s ∂volume.restrict (Ioc τ T), ∀ᵐ y,
      GoodAt P X Y u v a C D s y := by
  obtain ⟨C,hC,D,hD,he⟩ := good_at hx hy ha hτ
  have hh := Measure.ae_ae_of_ae_prod he
  refine ⟨C,hC,D,hD,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc τ T ⊆ Ioi 0 from
    fun _ h => hτ.trans h.1) hh,ae_restrict_mem measurableSet_Ioc] with s hs ht
  exact hs.mono fun y hy => hy ht.1.le

end StableHeat.Jump
