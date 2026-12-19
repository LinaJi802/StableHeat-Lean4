import checks.ProbabilityOfEntry

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
inductive EntryMass (a d C δ b M R L h : ℝ) : ℝ → Prop
  | ofPair
    {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
    {μ η : State} {z : ℝ} {H : Twin N μ η X Y u u'} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
    (q : Share H z) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L)
    (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput (changedLaw P X Y u u' μ η a z h Z) X Y u u' a z h d C Z) :
    EntryMass a d C δ b M R L h
      (bracketMean (changedLaw P X Y u u' μ η a z h Z)
        ((observed X Y u u' a z h d C b δ Z).admitted (period δ b) M) (ell h) (period δ b))


variable {B K M : ℝ}

theorem EntryMass.finite (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hδ : 0 < δ) (hb : exp 1 < b) (hM : 0 < M)
    (hw : Wide a h) (hs : scale a h ≤ h)
    (hy : EntryMass.{υ} a d C δ b M R L h y) :
    y ∈ Icc ((days (ell h) (period δ b)).real univ/ell h - stopError a ε D R L h -
      averageConstant a R D d c B C K / M) 1 := by
  cases hy with
  | ofPair q h₁ hm hz hl hI hD =>
    exact entry_bound q hd h₁ hm hw hs hz ht hI hD hc hl hδ hb hM

/-- The single height M works for all b, with no dependence on the family of solutions. -/
theorem quarter_entry (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hδ : 0 < δ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∀ b > exp 1, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
      (_hzero : Tendsto r l (𝓝[>] (0:ℝ))) (f : ι → ℝ),
      (∀ᶠ i in l, EntryMass.{υ} a d C δ b M R L (r i) (f i)) →
        1/4 ≤ liminf f l := by
  intro M b hb ι l _ r hzero F hF
  let A := averageConstant a R D d c B C K
  have hh := ((((time_fraction (period δ b)).comp ell_top).sub
    (stopError_zero a ε D R L)).sub_const (A/M)).comp hzero
  simp only [Function.comp_def,sub_zero] at hh
  have ht' : 1/4 ≤ 1/2-A/M := cutoff_gain A
  apply le_of_forall_lt_imp_le_of_dense
  intro e he
  refine liminf_bound ?_
  filter_upwards [hF,hzero.eventually (wide_eventually ha hp),hzero.eventually (gsmall ha),
    hh.eventually (lt_mem_nhds (he.trans_le ht'))] with i hi hw hs hu
  have hx := hi.finite hd hc ht hδ hb (cutoff_pos _) hw hs.1
  exact ⟨(le_of_lt hu).trans hx.1,hx.2⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.EntryMass.finite
#print axioms StableHeat.Growth.Sampling.quarter_entry

