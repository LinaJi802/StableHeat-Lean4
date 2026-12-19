import checks.TailByOscillation
import checks.ExcessLayer

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def tailConst (a : ℝ) := 8^a*(1+1/(a-1))

lemma tailConst_pos (ha : 1 < a) : 0 < tailConst a := by
  have := sub_pos.mpr ha
  unfold tailConst
  positivity
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

theorem integrate_tail (ht : t ∈ Icc (0:ℝ) 1) (hK : 2*m ≤ K) :
    (∫ w in {w | K < Mₜ t w}, Mₜ t w ∂P₀) ≤ m*(tailConst a*K^(1-a)) := by
  have hm := H.pos
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < 2*m) hK
  have hi := Manuscript.Mesh.excess_layer (mexcess a d μ ν t)
    H.ha.1 hk (by positivity : 0 ≤ 8^a*m)
    (fun _ h => ordinary_tail H ht (hK.trans h.le))
  let A := {w | K < Mₜ t w}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (mexcess ..)
  have he : A.indicator (Mₜ t) = (A.indicator (fun _ => K)) +
      fun w => max (Mₜ t w-K) 0 := by
    funext w
    rw [Pi.add_apply]
    by_cases h : w ∈ A
    · rw [indicator_of_mem h,indicator_of_mem h,max_eq_left (sub_nonneg.mpr
        (show K < Mₜ t w from h).le)]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem h,max_eq_right (sub_nonpos.mpr
        (le_of_not_gt (show ¬ K < Mₜ t w from h))),zero_add]
  rw [← integral_indicator hA,he,integral_add' ((integrable_const K).indicator hA) hi.int,
    integral_indicator hA,setIntegral_const,smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (ordinary_tail H ht hK) hk.le)
    hi.le).trans_eq ?_
  rw [sub_eq_add_neg (1:ℝ) a,rpow_add hk,rpow_one,tailConst]
  ring

theorem power_tail (ht : t ∈ Icc (0:ℝ) 1) (hK : 2*m ≤ K) :
    let E := {w | K < Mₜ t w}
    (Q₀).real E = m⁻¹*(∫ w, E.indicator (Mₜ t) w ∂P₀) ∧
    (Q₀).real E ≤ tailConst a*K^(1-a) := by
  have hE := measurableSet_lt (measurable_const (a := K)) (excess_meas a d μ ν t)
  dsimp only
  rw [H.event ht hE,integral_indicator ((flow a).le _ _ hE)]
  exact ⟨div_eq_inv_mul ..,(div_le_iff₀ H.pos).mpr
    ((integrate_tail H ht hK).trans_eq (mul_comm ..))⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.tailConst_pos
#print axioms StableHeat.Cut.Concentration.integrate_tail
#print axioms StableHeat.Cut.Concentration.power_tail

