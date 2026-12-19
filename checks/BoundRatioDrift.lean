import checks.LogViaCovariance
import checks.LocalRatios

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}

lemma Confining.pi_bound (H : Confining a C K) (ha : a ∈ Ioo (1:ℝ) 2) (h M : ℝ) :
    ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
      |piDrift a b D r x f g (spatial a C)| ≤ L := by
  have hm : BB (move a (carrier a (spatial a C))) := by
    rw [carrier_spatial ha]
    exact bell_move_bb _ _
  obtain ⟨A,hA⟩ := hm.bound
  obtain ⟨B,hB⟩ := (carrier_data ha H.positive.le).bound
  obtain ⟨E,hE⟩ := (square_profile ha C).bound
  let m := 2*(h^(-p a)*B*M)*M
  let z := (h^(-p a))^a * E
  let J₁ := M * (z*M+z*M^a*quadConstant a)
  refine ⟨max (2*(h^(-p a)*A*M)*M + m*p a + 2*J₁)
    ((K+ratioConstant a)*(1+localCap a h M)*m),?_⟩
  intro D r x b f g U hb
  have hn := U.normalized H hB
  have hv := infinite_data ha U.time x
  have hG := H.covariance_damping U.scene ha hb U.time U.gap U.dpos U.small
  have hK := add_pos H.constant (ratioConstant_pos ha)
  have ht := U.local_j
  have hl := (show 0 ≤ (1:ℝ) from zero_le_one).trans hn.1
  have hj := add_nonneg zero_le_one (ht.1.trans ht.2)
  refine abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ?_,le_trans hG.2.2 ?_⟩
  · have hH := abs_le.mp (U.heat_bound hm hA)
    have hV := Sampling.pi_bound U.scene ha U.time U.gap U.dpos
    have hp := mul_le_mul hn.2 hV.2 hV.1 (hl.trans hn.2)
    have hme : Measurable (centered r x (spatial a C)) :=
      (spatial_smooth ha C).continuous.measurable.comp
        (show Measurable (coord r x) by unfold coord; fun_prop)
    have hi := U.ratio_lower hb hv hme (fun _ => spatial_nn ha H.positive.le _)
      (spatial_data ha H.positive.le U.time x) (U.scaled_square H hE)
    have h₀ : 0 ≤ z := (mul_nonneg (rpow_nonneg (hv.nn 0) _)
      (spatial_nn ha H.positive.le _)).trans (U.scaled_square H hE 0)
    have hr : 0 ≤ J₁ := by
      have := U.nonneg
      have := quadConstant_nn a
      unfold J₁; positivity
    have hq := (mul_le_mul_of_nonneg_left hi U.time.le)
    have hq' := mul_le_mul_of_nonneg_right U.clock.2 hr
    rw [piDrift,base_heat ha]
    change -J₁ ≤ _ at hi
    change r * -J₁ ≤ _ at hq
    dsimp only [m]
    linarith only [hH.1,hp,hq,hq']
  · exact le_max_of_le_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ht.2) hK.le) hn.2 hl (mul_nonneg hK.le hj))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Confining.pi_bound

