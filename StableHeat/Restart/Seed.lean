import StableHeat.Shift.Independent
import StableHeat.Tight.Mass

/-! Restarting the killed linear part by the heat semigroup, including a possible jump at the restart time. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


structure Continuation (a d : ℝ) (μ : State) (ω : World) (s : ℝ) (ν : State) (ϖ : World) : Prop where
  ha : 0 < a
  hs : 0 ≤ s
  start : (ν : Measure ℝ) = rawState a d μ s ω
  tail : N ϖ = recent s (N ω)

lemma restart (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂base a, Continuation a d μ ω s (state a d μ s ω) (future a s ω) := by
  filter_upwards [good ha hd μ,future_N a hs] with ω h k
  have hh := zero_lt_one.trans ha.1
  exact ⟨hh,hs,h.raw hh hd.le _,k⟩

lemma survival_add (a d s t) : survival a d (s+t) = survival a d s * survival a d t := by
  rw [survival,survival,survival,mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

lemma heat_int (μ : State) (hs : 0 ≤ s) (ht : 0 < t) (x) :
    (∫⁻ y, ENNReal.ofReal (heatTest t x y) ∂diffuse s μ) = heat μ (s+t) x := by
  have hh := heatTest_data ht x
  rw [← ofReal_integral_eq_lintegral_ofReal hh.toBB.integrable (ae_of_all _ hh.nn),
    diffuse_dual _ hs hh.toBB,heat_chain _ hs ht]
  rfl

lemma earlier_response (a d μ ω) (ht : 0 < t) (x) (p : Mark) :
    survival a d t * (∫⁻ y, ENNReal.ofReal (heatTest t x y) ∂response a d μ s ω p) =
    (later s)ᶜ.indicator (fun p => carry a d (s+t) x p * bill a d μ ω p) p := by
  rw [response]
  split
  · rename_i hp
    have hn := sub_nonneg.mpr hp.2
    have he : p ∈ (later s)ᶜ := by simp [not_lt.mpr hp.2]
    rw [indicator_of_mem he,lintegral_smul_measure,smul_eq_mul,heat_int _ hn ht,carry,
      ite_eq_left (show 0 < p.1 ∧ p.1 < s+t from ⟨hp.1,by linarith [hp.2]⟩),
      show s+t-p.1 = s-p.1+t by ring,survival_add,heat,M_atom]
    ac_rfl
  · rename_i hp
    rw [lintegral_zero_measure,mul_zero]
    by_cases hv : s < p.1
    · exact (indicator_of_notMem (show p ∉ (later s)ᶜ by simp [hv]) _).symm
    have hn : ¬0 < p.1 := fun h => hp ⟨h,le_of_not_gt hv⟩
    rw [indicator_of_mem (show p ∈ (later s)ᶜ by simp [hv])]
    simp [carry,hn]

namespace Continuation
variable (R : Continuation a d μ ω s ν ϖ)
include R

lemma seed_eq (ht : 0 < t) (x) :
    seed a d ν t x = seed a d μ (s+t) x +
      ∫⁻ p in (later s)ᶜ, carry a d (s+t) x p * bill a d μ ω p ∂N ω := by
  have hu := add_pos_of_nonneg_of_pos R.hs ht
  have he : heat ν t x = ∫⁻ y, ENNReal.ofReal (heatTest t x y) ∂(ν : Measure ℝ) := by
    simpa [diffuse] using (heat_int ν (s := 0) le_rfl ht x).symm
  have hm := mresponse a d μ (measurable_const (a := s))
    (measurable_const (a := ω)) measurable_id'
  rw [seed,ite_eq_left ht,he,R.start,rawState,lintegral_add_measure,first,
    lintegral_smul_measure,smul_eq_mul,heat_int _ R.hs ht,
    Measure.lintegral_bind hm.aemeasurable (heatTest_data ht x).meas.ennreal_ofReal.aemeasurable,
    mul_add,seed,ite_eq_left hu,survival_add,
    ← lintegral_const_mul' (survival a d t) _ (show survival a d t ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_indicator (later_meas s).compl]
  congr 1
  · ac_rfl
  · exact lintegral_congr (fun p => earlier_response _ _ _ _ ht _ _)

end Continuation
end StableHeat.Cut
