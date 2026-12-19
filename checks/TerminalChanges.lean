import checks.ObservationIdentity
import checks.Localization

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}

lemma B_mono (ha : a ∈ Ioo (1:ℝ) 2) (he : ε ∈ Ioc (0:ℝ) 1)
    (hf : Data f) (hg : Data g) (ht : 0 < t) (x) :
    B a (pulse a ε) (fun y => f y+g y) t x ≤ B a (pulse a ε) f t x := by
  exact le_of_mul_le_mul_left (le_of_tendsto_of_tendsto
    (B_flow_limit ha he.1 (hf.add hg) t x) (B_flow_limit ha he.1 hf t x)
    ((eventually_hit ha he).mono fun _ H => H.mono hf hg ht x)) (rpow_pos_of_pos he.1 _)

lemma B_before (ha : a ∈ Ioo (1:ℝ) 2) (he : ε ∈ Ioc (0:ℝ) 1)
    (hf : Data f) (J : Local a R L h g) (ht : 0 < t) (x) :
    B a (pulse a ε) f t x ≤ exp (a*L^(a-1)*(t/h)) *
      B a (pulse a ε) (fun y => f y+g y) t x := by
  have hh := le_of_tendsto_of_tendsto (B_flow_limit ha he.1 hf t x)
    ((B_flow_limit ha he.1 (hf.add J.hg) t x).const_mul _)
    ((eventually_hit ha he).mono fun _ H => H.initial hf J ht x)
  rw [mul_left_comm (exp _)] at hh
  exact le_of_mul_le_mul_left hh (rpow_pos_of_pos he.1 _)

lemma Model.B_whole (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1)
    (hf : Data f) (J : Local a R L h g) (hh : ε ≤ h) (ht : h ≤ t) (x) :
    B a (pulse a ε) f t x ≤ exp ((a+M.lateFee R)*L^(a-1)) *
      B a (pulse a ε) (fun y => f y+g y) t x := by
  have hh' := le_of_tendsto_of_tendsto (B_flow_limit M.ha he.1 hf t x)
    ((B_flow_limit M.ha he.1 (hf.add J.hg) t x).const_mul _)
    ((eventually_hit M.ha he).mono fun _ H => M.whole H hf J hh ht x)
  rw [mul_left_comm (exp _)] at hh'
  exact le_of_mul_le_mul_left hh' (rpow_pos_of_pos he.1 _)

end StableHeat.Mix

#print axioms StableHeat.Mix.B_mono
#print axioms StableHeat.Mix.B_before
#print axioms StableHeat.Mix.Model.B_whole

