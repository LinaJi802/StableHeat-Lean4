import StableHeat.Aim.Time

/-! A deterministic choice of terminal pole and spatial centre. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def portion (a δ S h ξ : ℝ) (u v : Density Ω) (B : Ω × ℝ → ℝ)
    (p : (Ω × ℝ) × ℝ × ℝ) :=
  B p.1 * aim a δ h ξ ((p.1.2-S)/h) (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

lemma portion_meas (ha : a ∈ Ioo (1:ℝ) 2) (δ S h ξ) (hu : Predictable ℱ u)
    (hv : Predictable ℱ u') (hb : Measurable B) :
    Measurable (portion a δ S h ξ u u' B) :=
  (hb.comp measurable_fst).mul (aim_meas
    (f := fun p : (Ω × ℝ) × ℝ × ℝ => u p.1.2 p.1.1)
    (g := fun p => u' p.1.2 p.1.1) ha δ h ξ (by fun_prop) measurable_snd
    ((uncurried hu).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    ((uncurried hv).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

lemma Twin.choose (H : Twin N μ η X Y u u') (hl : 19/10 ≤ a) (hc : Envelope a C)
    (hh : 0 < h) (hd : 0 < δ) (hs : 0 ≤ S) (ht : S+h ≤ 1)
    (hp : Stake P ℱ S I) (hM : 0 ≤ M)
    (k : Meter P ℱ S (S+h) (gate (2*M) n u u'))
    (hw : (2*δ+C*h^(-p a)*(2*win P I X Y (S+h) M))*40 < ε) (ξ : ℝ) :
    ∃ q : ℝ × ℝ, (q.1 ∈ Ioc (1/2:ℝ) 1 ∧ q.2 ∈ Ioc (-1:ℝ) 1) ∧
      Budget (clock P S (S+h))
        (fun w => portion a δ S h ξ u u' (drain I S (gate (2*M) n u u')) (w,q)) ε := by
  have hC := hc.1
  have hb := (((k.unit hp).scale (show 0 ≤ 2*δ by positivity)).add
    ((k.exit H hp hs ht hM).scale (show 0 ≤ C*h^(-p a) by positivity))).mul_right
      (show (0:ℝ) ≤ 40 by norm_num)
  rw [mul_one] at hb
  have hm := portion_meas H.ha δ S h ξ H.high.predictable H.low.predictable (k.drain_meas hp)
  have he : ∀ᵐ q ∂sample, q.1 ∈ Ioc (1/2:ℝ) 1 ∧ q.2 ∈ Ioc (-1:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  refine (Budget.full hm hb (σ := sample) ?_).choose he (by rw [sample_size,one_mul]; exact hw)
  filter_upwards [H.scene hs ht,k.drain_nn hp] with w hwd hw
  apply ((hwd.aim H.ha hl hc hh hd ξ ((w.2-S)/h)).scale hw).bigger
  unfold equity
  exact le_of_eq (by ring)

end StableHeat.Growth
