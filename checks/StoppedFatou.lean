import checks.MassLocalization

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Fatou for estimates obtained by stopping centered integrals.
The upper functions may depend on n even when the target no longer
changes on the path. We only need an eventual lower bound for them. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {I M B : Ω → ℝ} {L : ℕ → Ω → ℝ}

structure Centered (P : Measure Ω) (M : Ω → ℝ) : Prop where
  int : Integrable M P
  zero : (∫ w, M w ∂P) = 0

lemma Centered.add (h : Centered P M) (k : Centered P I) :
    Centered P (fun w => M w + I w) := by
  refine ⟨h.int.add k.int,?_⟩
  rw [integral_add h.int k.int,h.zero,k.zero,zero_add]

lemma Centered.scale (h : Centered P M) (c) : Centered P (fun w => c * M w) := by
  refine ⟨h.int.const_mul c,?_⟩
  rw [integral_const_mul,h.zero,mul_zero]

lemma centered_cap (hi : Budget P I b) (hm : Centered P M) (hn : 0 ≤ᵐ[P] fun w => I w + M w) :
    Budget P (fun w => I w + M w) b := by
  refine ⟨hn,hi.int.add hm.int,?_⟩
  rw [integral_add hi.int hm.int,hm.zero,add_zero]
  exact hi.le

lemma fatou_cap (hl : ∀ n, Budget P (L n) b)
    (hm : AEMeasurable I P) (hn : 0 ≤ᵐ[P] I)
    (he : ∀ᵐ w ∂P, ∀ᶠ n in atTop, I w ≤ L n w) :
    Budget P I b := by
  have hx (n) : AEMeasurable (fun w => ENNReal.ofReal (L n w)) P :=
    (hl n).int.aemeasurable.ennreal_ofReal
  apply budget_cap hm hn (hl 0).pos
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hx).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [he] with w hw
    exact le_liminf_of_le (by isBoundedDefault)
      (hw.mono fun _ h => ENNReal.ofReal_le_ofReal h)
  apply liminf_le_of_le (by isBoundedDefault)
  intro x hx
  obtain ⟨n,h⟩ := hx.exists
  exact h.trans (hl n).cap

theorem stopped_fatou (hb : Budget P B b) (hl : ∀ n, Centered P (L n))
    (hm : AEMeasurable I P) (hn : 0 ≤ᵐ[P] I)
    (hp : ∀ᵐ w ∂P, ∀ n, 0 ≤ B w + L n w)
    (he : ∀ᵐ w ∂P, ∀ᶠ n in atTop, I w ≤ B w + L n w) :
    Budget P I b :=
  fatou_cap (L := fun n w => B w + L n w)
    (fun n => centered_cap hb (hl n) (hp.mono fun _ h => h n)) hm hn he

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.centered_cap
#print axioms StableHeat.Growth.Sampling.fatou_cap
#print axioms StableHeat.Growth.Sampling.stopped_fatou

