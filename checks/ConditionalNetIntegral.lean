import checks.IntegratedConditionalMass

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma net_integral_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (hs : 0 ≤ s) (t) : Integrable (netIntegral a d u s t) (base a) := by
  have hi := net_integrable ha hd hu hs t (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hi
  exact hi.integral_prod_right

theorem net_integral_cond (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    (base a)[netIntegral a d u s t | flow a s] =ᵐ[base a]
      (fun w => (t-s)*net (evolve a d u s w)) := by
  have hm : Measurable[flow a s] (fun w => (t-s)*net (evolve a d u s w)) :=
    measurable_const.mul (excess_meas a d u.1 u.2 s)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le s)
    (net_integral_int ha hd hu hs t) ?_ ?_ hm.aestronglyMeasurable).symm
  · exact fun _ _ _ => ((hu.mean ha hd hs).1.int.const_mul (t-s)).integrableOn
  exact fun _ hA _ => (net_integral_event ha hd hu hs ht hA).symm

lemma drift_by_net (ha : 0 < a) (hd : 0 ≤ d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L)
    (ho : ∀ r, Ordered (evolve a d u r w)) (hs : 0 ≤ s) (ht : s ≤ t) :
    testedDrift a d u f t w - testedDrift a d u f s w ≤ (1/2*L)*netIntegral a d u s t w := by
  rw [drift_increment ha hd hi hj hf hs ht,netIntegral,← integral_const_mul]
  have hc := eval_continuous hf.reg.lap_cont hf.curvature
  have h₁ := along (X := state a d u.1) hc (hi.cadlag ha hd) hs t
  have h₂ := along (X := state a d u.2) hc (hj.cadlag ha hd) hs t
  have h₃ := along (X := state a d u.1) mass_cont (hi.cadlag ha hd) hs t
  have h₄ := along (X := state a d u.2) mass_cont (hj.cadlag ha hd) hs t
  refine integral_mono ((h₁.sub h₂).const_mul (1/2:ℝ)) ((h₃.sub h₄).const_mul (1/2*L)) ?_
  intro r
  change testedRate f (evolve a d u r w) ≤ 1/2*L*net (evolve a d u r w)
  rw [testedRate,mul_assoc]
  exact mul_le_mul_of_nonneg_left (diff_bound (ho r) (lap_test hf)
    (fun x => (le_abs_self _).trans (hf.curvature x))) (by norm_num)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.net_integral_int
#print axioms StableHeat.Cut.Concentration.net_integral_cond
#print axioms StableHeat.Cut.Concentration.drift_by_net

