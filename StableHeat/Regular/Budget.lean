import StableHeat.Regular.Path
import StableHeat.Picard.Representation
import StableHeat.Picard.Predictable

/-! A Fubini estimate for compensated and uncompensated integrands. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

open Function
variable {H : World → Mark → ℝ}

lemma density_nn (a d μ t ω x) : 0 ≤ density a d μ t ω x := ENNReal.toReal_nonneg
lemma mdensity {S : Type*} [MeasurableSpace S] {r x : S → ℝ} {w : S → World}
    (a d μ) (ht : Measurable r) (hw : Measurable w) (hx : Measurable x) :
    Measurable fun i => density a d μ (r i) (w i) (x i) :=
  ((mlimit _ _ _).comp hw ht hx).ennreal_toReal

lemma density_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) (x) :
    Budget (base a) (fun ω => density a d μ t ω x) (M t x μ) := by
  refine Budget.of_cap ((predictable a d μ).sample t x)
    (ae_of_all _ fun _ => density_nn _ _ _ _ _ _) (M_nn ht _ _) ?_
  exact (lintegral_mono (fun ω => ENNReal.ofReal_toReal_le
    (a := limit a d μ ω t x))).trans (control ha hd μ t ht x)

lemma fubini (a) (hm : Measurable (uncurry H)) (_hn : ∀ ω p, 0 ≤ H ω p) :
    (∫⁻ p, ENNReal.ofReal (uncurry H p) ∂(base a).prod (intensity a)) =
    ∫⁻ r in Ioi (0:ℝ), ∫⁻ x, ∫⁻ ω, ∫⁻ z,
      ENNReal.ofReal (H ω (r,x,z)) ∂nu a ∂base a ∂volume ∂volume := by
  have hh := hm.ennreal_ofReal
  have hu : Measurable (fun p => ∫⁻ ω, ENNReal.ofReal (H ω p) ∂base a) :=
    (hh.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_prod_symm _ hh.aemeasurable]
  refine (lintegral_prod (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume.prod (nu a))
    _ hu.aemeasurable).trans ?_
  refine lintegral_congr fun r => ?_
  refine (lintegral_prod _ (hu.comp ((measurable_const (a := r)).prodMk measurable_id')).aemeasurable).trans ?_
  refine lintegral_congr fun x => ?_
  exact lintegral_lintegral_swap (hh.comp (measurable_snd.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))).aemeasurable

lemma schedule {C : ℝ} (hm : Measurable (uncurry H)) (hn : ∀ ω p, 0 ≤ H ω p)
    (hs : 0 ≤ s) (ht : ∀ ω p, p.1 ∉ Ioc s t → H ω p = 0)
    (hi : Budget (volume.restrict (Ioc s t)) g C)
    (he : ∀ r ∈ Ioc s t, Budget volume (F r) (g r))
    {G : ℝ → ℝ → World → ℝ}
    (hh : ∀ r ∈ Ioc s t, ∀ x, Budget (base a) (G r x) (F r x))
    (hb : ∀ r ∈ Ioc s t, ∀ x ω, Budget (nu a) (fun z => H ω (r,x,z)) (G r x ω)) :
    Budget ((base a).prod (intensity a)) (uncurry H) C := by
  refine Budget.of_cap hm (ae_of_all _ fun _ => hn _ _) hi.pos
    ((fubini a hm hn).trans_le (le_trans ?_ hi.cap))
  rw [← Measure.restrict_restrict_of_subset (show Ioc s t ⊆ Ioi 0 from
    fun _ hr => hs.trans_lt hr.1),← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Ioc s t
  · rw [indicator_of_mem hr]
    refine le_trans ?_ (he _ hr).cap
    refine lintegral_mono fun x => le_trans ?_ (hh _ hr x).cap
    exact lintegral_mono fun ω => (hb r hr x ω).cap
  · have hz (ω x z) : H ω (r,x,z) = 0 := ht ω _ hr
    simp only [hz,ENNReal.ofReal_zero,
      lintegral_zero,zero_le]

end StableHeat.Cut
