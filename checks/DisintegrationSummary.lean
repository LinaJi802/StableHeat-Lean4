import checks.ConditionedPanelMass

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Joint Paper
variable {j : Side} {Q : Measure Record} {Z : Ω → Record} {f : ℝ → ℝ}
  {B : ℕ → ℕ}

variable {I : Type*} [MeasurableSpace I] {key₀ : Ω → I}

def Side.fullConvergence (j : Side) (Q : Measure Record) (a : ℝ) : Prop :=
  ∀ f, Test f → ∀ t ∈ Icc (0:ℝ) 1,
    TendstoInMeasure Q (j.cutPayment a f t) atTop (output j.trace f 0 t)

lemma Side.full_convergence [IsProbabilityMeasure Q] (hl : Law a Q)
    (ha : a ∈ Ioo (1:ℝ) 2)
    (hh : Segment hl.noise μ (j.live Q) (j.liquid Q) 1) : j.fullConvergence Q a := by
  intro f hf t ht
  have hw := (evolution_of_segment hh ha).equation f hf t ht.1 ht.2
  have hm := field_known 0 t a (j.liquid_pred Q) hf.meas
  have hv := boundedField_limit ha ht.1 hw hm (fun _ _ h => ite_eq_right h)
  exact hv

theorem RandomTwin.disintegration [IsProbabilityMeasure P] (H : RandomTwin N X Y u v)
    (hb : Measurable[ℱ 0] key₀) {x y : I → State} (hx : Measurable x) (hy : Measurable y)
    (he : X 0 =ᵐ[P] x ∘ key₀) (hf : Y 0 =ᵐ[P] y ∘ key₀) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ j : Side, MeasurableSet {R | j.ProbeLimit a 1 k R}) ∧
      (∀ᵐ R ∂P.map (encode N X Y), ∀ j : Side, j.ProbeLimit a 1 k R) ∧
      ∀ᵐ i ∂P.map key₀, let Q := branch N X Y key₀ i
        Conditioned a Q (x i) (y i) ∧ averaged Side.high Q (x i) ∧ averaged Side.low Q (y i) ∧
        (∀ j : Side, j.fullConvergence Q a) ∧ ∀ᵐ R ∂Q, ∀ j : Side, j.ProbeLimit a 1 k R := by
  obtain ⟨k,hk,hp⟩ := H.probes
  refine ⟨k,hk,fun j => j.probeLimit_meas a 1 k,hp,?_⟩
  filter_upwards [H.split_by_bands hb hx hy he hf,transfer_ae
    (mencode N H.high.observed H.low.observed) (hb.mono (ℱ.le _) le_rfl) hp] with i hi hm
  exact ⟨hi,hi.masses.1,hi.masses.2,fun j => by
    cases j
    · exact Side.full_convergence hi.law H.ha hi.twin.high
    · exact Side.full_convergence hi.law H.ha hi.twin.low,hm⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.full_convergence
#print axioms StableHeat.Restart.RandomTwin.disintegration

