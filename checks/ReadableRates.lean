import checks.FiveRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Measurability of the combined mark integrals as the state, site,
clock and gap vary. -/
variable {I : Type*} [MeasurableSpace I]

lemma full_read {V f g : I → ℝ → ℝ} {D r : I → ℝ}
    (hV : Measurable (Function.uncurry V)) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable D) (hr : Measurable r) (a : ℝ)
    {H : ℝ → Kernel}
    (hH : Measurable (fun q : ℝ × ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    Measurable (fun i => full a (r i) (V i) (f i) (g i) (H (D i))) := by
  have hv : Measurable (fun q : I × ℝ => bg a (V q.1) (g q.1) q.2) := by
    unfold bg base root
    unfold Function.uncurry at *
    fun_prop
  have hx : Measurable (fun q : I × ℝ => dx a (V q.1) (f q.1) (g q.1) q.2) := by
    unfold dx offset root
    unfold Function.uncurry at *
    fun_prop
  have hp : Measurable (fun q : I × (ℝ × ℝ) => (q.1,q.2.1)) := by fun_prop
  have hm : Measurable (fun q : I × (ℝ × ℝ) => field a (V q.1) (f q.1) (g q.1) (H (D q.1)) q.2) :=
    hH.comp ((hd.comp measurable_fst).prodMk ((hv.comp hp).prodMk ((hx.comp hp).prodMk
      (measurable_snd.comp measurable_snd))))
  exact hr.mul (hm.stronglyMeasurable.integral_prod_right' (ν := marks a)).measurable

lemma background_read {V g : I → ℝ → ℝ} {r : I → ℝ}
    (hV : Measurable (Function.uncurry V)) (hg : Measurable (Function.uncurry g))
    (hr : Measurable r) (a : ℝ) : Measurable (fun i => U a (r i) (V i) (g i)) :=
  hr.mul ((hg.mul (hV.pow_const a)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

structure RateRead (P : I → LogRates) : Prop where
  cost : Measurable (fun i => (P i).cost)
  like : Measurable (fun i => (P i).like)
  gap : Measurable (fun i => (P i).gap)
  likeVar : Measurable (fun i => (P i).likeVar)
  gapVar : Measurable (fun i => (P i).gapVar)

theorem rates_read {f g : I → ℝ → ℝ} {D r x : I → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable D) (hr : Measurable r)
    (hx : Measurable x) :
    RateRead (fun i => rates a (D i) (r i) (x i) (f i) (g i)) := by
  have hv : Measurable (Function.uncurry (fun i => infiniteTest a (r i) (x i))) :=
    profile_meas ha (hr.comp measurable_fst) (hx.comp measurable_fst) measurable_snd
  have hc := (background_read hv hg hr a).add (measurable_J hv hf hg hd hr a)
  refine ⟨hc,full_read hv hf hg hd hr a (H := entropyRate) ?_,
    full_read hv hf hg hd hr a (H := drift (8/9)) ?_,
    full_read hv hf hg hd hr a (H := variation) ?_,
    full_read hv hf hg hd hr a (H := bracket (8/9)) ?_⟩
  · unfold entropyRate ent factor boost; fun_prop
  · unfold drift tilt jump boost; fun_prop
  · unfold variation factor boost; fun_prop
  · unfold bracket tilt jump boost; fun_prop

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.full_read
#print axioms StableHeat.Growth.Sampling.rates_read

