import checks.TallyLimit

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

theorem bounded_transfer (RR : Reader a P ℱ M) (Lw : PastLaw Q Q' ℱ t Z)
    (hq : Q ≪ P) (hd : Box a 0 t D₀) (hc : ∫⁻ w, M w D₀ ∂Q ≠ ∞)
    (hK : MarkTest ℱ K) (hB : B < ∞) (hb : ∀ q, K q ≤ B) :
    AEMeasurable (tally M D₀ (jumpWeight Z K)) Q ∧
    (∫⁻ w, tally M D₀ (jumpWeight Z K) w ∂Q) = ∫⁻ w, tally M D₀ K w ∂Q' := by
  obtain ⟨C,hC,hZ⟩ := Lw.bound
  have hs := weight_limit Lw hd hK hC hZ hB hb (hq.ae_le (RR.finite Lw.time hd))
  have hm (j) := (weighted_parts RR Lw hd j hK).1
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm hs,?_⟩
  have hh : (∫⁻ w, C*B*M w D₀ ∂Q) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC.ne hB.ne)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne hB.ne) hc
  have hu := tendsto_lintegral_of_dominated_convergence' (fun w => C*B*M w D₀)
    hm (fun j => hZ.mono fun _ hw => tally_bound Lw.time hw hb j M) hh hs
  exact tendsto_nhds_unique hu (tendsto_const_nhds.congr'
    (Eventually.of_forall fun j => (weighted_parts RR Lw hd j hK).2.symm))

lemma sup_truncation (r : ℝ≥0∞) : (⨆ n : ℕ, min r (n:ℝ≥0∞)) = r := by
  rw [show (fun n : ℕ => min r (n:ℝ≥0∞)) = (fun n : ℕ => r ⊓ (n:ℝ≥0∞)) from rfl,
    ← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bounded_transfer
#print axioms StableHeat.Growth.Sampling.sup_truncation

