import checks.LocalProduct

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Fixed-b, finite-ℓ lower bound, before inserting (4.16). -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Windows Ω} {u : ℝ}

def bracketMean (P : Measure Ω) (F : Ω → ℝ → ℝ) (l L : ℝ) :=
  (∫ t, ∫ w, F w t ∂P ∂days l L) / l

def WideScreen (Q : Windows Ω) (a C b l L D R : ℝ) (w : Ω) :=
  ∀ u ∈ Ioo (l/2+L) (l-1), Q.localAt a C b l L D R u w

theorem product_average [IsProbabilityMeasure P]
    (hl : 0 < l) (h₀ : 0 ≤ entryValue a C b L D R)
    (he : ∀ᵐ w ∂P, WideScreen Q a C b l L D R w)
    (hi : AEMeasurable (Function.uncurry (Q.paid a b L R)) (P.prod (days l L)))
    (hw : Integrable (Function.uncurry (Q.spent a C b l L D R)) (P.prod (days l L)))
    (hy : (∫ q, Function.uncurry (Q.spent a C b l L D R) q ∂P.prod (days l L)) ≤ x)
    (hp : ProductInput P Q a C b l L R) :
    ((days l L).real univ * entryValue a C b L D R - x) / l ≤
      bracketMean P (Q.paid a b L R) l L := by
  have hx := finite_joint hi (he.mono fun _ hv =>
    (days_in l L).mono fun _ hu => (hv _ hu).2.2.paid)
  rw [bracketMean,div_le_div_iff_of_pos_right hl,sub_le_iff_le_add]
  refine integrate_floor hx hw hy (integrable_const _) ?_
  filter_upwards [days_in l L,hp.drift,hp.balance,hx.prod_left_ae,hw.prod_left_ae]
    with v hv hd hb hf hg
  exact product_floor h₀ (he.mono fun _ h => h _ hv) hd hb hf.aemeasurable hg

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.product_average

