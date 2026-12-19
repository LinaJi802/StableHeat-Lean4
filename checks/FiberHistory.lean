import checks.BalanceTransfer

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}
variable [IsProbabilityMeasure P] {H : Twin N μ η X Y u u'}
open Laplace

def ratioG (X Y : Path Ω) (μ η : State) (a z h t x s : ℝ) (w : Ω) :=
  ENNReal.ofReal (G X Y a z h t x s w / Laplace.start μ η a z h t x)

omit m [IsProbabilityMeasure P] in
lemma G_ceiling (ha : a ∈ Ioo (1:ℝ) 2) (hz : 0 < z) (hh : 0 < h) (hs : s ≤ t)
    (X Y : Path Ω) (x : ℝ) (w : Ω) : G X Y a z h t x s w ≤ 1/z := by
  have hv : Data (cone a (t+h) x s) := infinite_data ha (show 0 < t+h-s by linarith) x
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (neg_nonpos.mpr
      (eval_nn _ hv.nn)))) hz.le

theorem fiber_history (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < Laplace.start μ η a z h t x) :
    PastLaw P (fiber P X Y μ η a z h t x) ℱ t (ratioG X Y μ η a z h t x) := by
  refine ⟨ht.1,withDensity_absolutelyContinuous _ _,fun s hs => ?_,fun s hs A hA => ?_,?_,?_⟩
  · exact ((Laplace.int H hs.1 hs.2 ht.2 hh z x).aemeasurable.div_const _).ennreal_ofReal
  · have hb : ∀ᵐ w ∂P, 0 ≤ G X Y a z h t x s w / Laplace.start μ η a z h t x :=
      (bounds q ht.2 hh x).mono fun _ hw => div_nonneg (hw s hs).1 he.le
    rw [fiber_event q ht hh he hs hA,← integral_div,
      ofReal_integral_eq_lintegral_ofReal
        ((Laplace.int H hs.1 hs.2 ht.2 hh z x).div_const _).integrableOn (ae_restrict_of_ae hb)]
    rfl
  · exact ⟨_,ENNReal.ofReal_lt_top (r := 1/z/Laplace.start μ η a z h t x),
      ae_of_all _ fun w s hs => ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (G_ceiling H.ha q.positive hh hs.2 X Y x w) he.le)⟩
  · filter_upwards [Laplace.right H ht.1 hh z x] with w hw s hs
    have hv := (hw s).tendsto.comp (Round.limit s)
    change Tendsto (fun j => G X Y a z h t x (look t (Round.idx j s)) w) atTop
      (𝓝 (G X Y a z h t x (min (max s 0) t) w)) at hv
    rw [max_eq_left hs.1.le,min_eq_left hs.2] at hv
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hv.div_const (Laplace.start μ η a z h t x))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.G_ceiling
#print axioms StableHeat.Growth.Sampling.fiber_history

