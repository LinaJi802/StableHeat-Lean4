import checks.LocalEnvelope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}

def jumpMean (a b D r x : ℝ) (f g : ℝ → ℝ) (C : ℝ) (T : ℝ → ℝ → ℝ) :=
  let m := ratio a D r x f g (spatial a C)
  r * ∫ q, tilted a b D (infiniteTest a r x) f g (centered r x (spatial a C)) m (T m) q
    ∂marks a

theorem Confining.moment_bound (H : Confining a C K) (ha : a ∈ Ioo (1:ℝ) 2) (h M : ℝ) :
    ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
      let T := jumpMean a b D r x f g C
      T (fun _ j => j^2) ∈ Icc 0 L ∧
      T (fun m j => logShift m j ^ 2) ∈ Icc 0 L ∧ T correction ∈ Icc 0 L := by
  obtain ⟨B,hB⟩ := (carrier_data ha H.positive.le).bound
  obtain ⟨E,hE⟩ := (square_profile ha C).bound
  let Z := (h^(-p a))^a*E
  let L := 2*(h^(-p a)*B*M)*M
  let F₁ := M * (2*(Z + (poleCap a h)^a * L^2)*M^a) * quadConstant a
  refine ⟨2*F₁,?_⟩
  intro D r x b f g U hb
  have hn := U.normalized H hB
  have hi := mul_le_mul_of_nonneg_right (U.envelope_le hn hE) (quadConstant_nn a)
  let m := ratio a D r x f g (spatial a C)
  have bound {T : ℝ → ℝ → ℝ} (hT : MomentAt a b D r x f g (spatial a C) (T m)) :
      jumpMean a b D r x f g C T ∈ Icc 0 (2*F₁) := by
    have hg := hT.2.2.trans hi
    exact ⟨mul_nonneg U.time.le hT.2.1,mul_le_mul U.clock.2 hg hT.2.1 (by norm_num)⟩
  obtain ⟨hu,hv,hw⟩ := H.moments U.scene ha hb U.time U.gap U.dpos
  exact ⟨bound hu,bound hv,bound hw⟩

lemma Confining.log_bound (H : Confining a C K) (ha : a ∈ Ioo (1:ℝ) 2) (h M : ℝ) :
    ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
      |logPiDrift a b D r x f g (spatial a C)| ≤ L := by
  obtain ⟨B,hB⟩ := H.pi_bound ha h M
  obtain ⟨E,hE⟩ := H.moment_bound ha h M
  refine ⟨B+E,?_⟩
  intro D r x b f g U hb
  have hm := (H.normalized U.scene ha U.time U.gap U.dpos).1
  have ht := (hE U hb).2.2
  unfold logPiDrift
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div]
    exact (div_le_self (abs_nonneg _) (hm.trans (le_abs_self _))).trans (hB U hb)
  · exact (abs_of_nonneg ht.1).le.trans ht.2

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Confining.moment_bound
#print axioms StableHeat.Growth.Sampling.Confining.log_bound

