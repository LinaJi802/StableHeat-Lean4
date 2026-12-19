import checks.InclinedLimit

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

def shiftFlow (k : ℝ) : Surface := fun _ _ => k

lemma shift_flow (hk : 0 ≤ k) : Flow (shiftFlow k) Ito.zero := by
  refine ⟨⟨measurable_const,fun _ => continuous_const,fun _ => continuous_const,
    k,hk,fun _ _ => (abs_of_nonneg hk).le⟩,Ito.zero_field,fun _ _ => hk,?_⟩
  intro t _ x
  simp [shiftFlow,Ito.zero,J,back,Heat.P]

def trial (X Y : Path Ω) (k T : ℝ) (F : Surface) (r : ℝ) (w : Ω) :=
  Dynkin.obs (fun _ => k) (F (T-r)) (X r w) (Y r w)

def changeAt (X Y : Path Ω) (k T : ℝ) (F : Surface) (r : ℝ) (w : Ω) :=
  (trial Y Y k T F r w - trial X Y k T F r w)/k

def reading (Y : Path Ω) (T : ℝ) (F : Surface) (r : ℝ) (w : Ω) :=
  observe (Y r w) (F (T-r))

def flux (a T : ℝ) (F : Surface) (u v : Density Ω) (q : Ω × ℝ) :=
  netRate a (F (T-q.2)) (u q.2 q.1) (v q.2 q.1)

def trialFlux (a k T : ℝ) (F : Surface) (u v : Density Ω) (q : Ω × ℝ) :=
  netSlope a k (F (T-q.2)) (u q.2 q.1) (v q.2 q.1)

omit m [IsProbabilityMeasure P] in
lemma trial_factor (X Y : Path Ω) (k T F r w) :
    trial X Y k T F r w = exp (-(k*mass (X r w))) * reading Y T F r w := by
  rw [trial,Dynkin.obs,value_const,neg_add,exp_add]
  rfl

omit m [IsProbabilityMeasure P] in
lemma change_eq (X Y : Path Ω) (k T F r w) :
    changeAt X Y k T F r w =
      (massTest k (mass (X r w)) - massTest k (mass (Y r w))) * reading Y T F r w := by
  rw [changeAt,trial_factor,trial_factor,massTest,massTest]
  ring

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.shift_flow
#print axioms StableHeat.Growth.Dyadic.trial_factor
#print axioms StableHeat.Growth.Dyadic.change_eq

