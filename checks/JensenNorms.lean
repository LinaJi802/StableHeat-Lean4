import checks.SmoothStrongOne

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

lemma value_mass (hf : Slice f) (hg : Slice g) :
    (∫ x, value q f g x) ≤ SPDE.total f + SPDE.total g := by
  rw [SPDE.total,SPDE.total,← integral_add hf.int hg.int]
  exact integral_mono (value_slice q hf hg).int (hf.int.add hg.int) (value_le q hf.nn hg.nn)

/-- Both norms in Step 1 are for Lebesgue measure on the entire line. -/
theorem both_norms (hh : 0 < h) (hf : Slice f) (hg : Slice g) :
    (∫ x, ‖av h x (value q f g)‖) + (∫ x, ‖smoothed q h x f g‖) ≤
      2*(SPDE.total f + SPDE.total g) := by
  have hv := value_slice q hf hg
  have ha := av_slice hv hh
  have hs := smoothed_slice q hh hf hg
  simp only [Real.norm_eq_abs,abs_of_nonneg (ha.nn _),abs_of_nonneg (hs.nn _)]
  have ht : (∫ x, smoothed q h x f g) ≤ ∫ x, av h x (value q f g) :=
    integral_mono hs.int ha.int (fun x => sub_nonneg.mp (gap_nn q hh hf hg x))
  rw [av_int hv hh] at ht ⊢
  linarith only [ht,value_mass q hf hg]

theorem state_norms {μ η : State} (hh : 0 < h) (hf : Represents μ f)
    (hg : Represents η g) :
    (∫ x, ‖av h x (value q f g)‖) + (∫ x, ‖smoothed q h x f g‖) ≤
      2*(mass μ + mass η) := by
  rw [← hf.total,← hg.total]
  exact both_norms q hh hf.slice hg.slice

lemma fall_L1_bound (hh : 0 < h) (hs : s+h ≤ T+1) (hf : Slice f) (hg : Slice g) :
    fall q T s h f g ≤ (∫ x, |av h x (value q f g) - value q f g x|) +
      ∫ x, |smoothed q h x f g - value q f g x| := by
  obtain ⟨hi,he⟩ := fall_eq q hh hs hf hg
  rw [weighted] at he
  have h₁ : Integrable (fun x => |av h x (value q f g) - value q f g x|) :=
    ((av_slice (value_slice q hf hg) hh).int.sub (value_slice q hf hg).int).abs
  have h₂ : Integrable (fun x => |smoothed q h x f g - value q f g x|) :=
    ((smoothed_slice q hh hf hg).int.sub (value_slice q hf hg).int).abs
  rw [← he,← integral_add h₁ h₂]
  refine integral_mono ((weight_int _ _ _).mp hi) (h₁.add h₂) (fun x => ?_)
  refine (mul_le_of_le_one_left (gap_nn q hh hf hg x) (omega_le _ _ _)).trans ?_
  exact (le_abs_self _).trans (abs_sub_le _ _ _ |>.trans_eq
    (congrArg (_ + ·) (abs_sub_comm (value q f g x) (smoothed q h x f g))))

end StableHeat.Physical

#print axioms StableHeat.Physical.value_mass
#print axioms StableHeat.Physical.both_norms
#print axioms StableHeat.Physical.state_norms
#print axioms StableHeat.Physical.fall_L1_bound

