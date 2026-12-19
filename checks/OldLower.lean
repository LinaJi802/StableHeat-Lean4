import checks.LocalScene

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}

lemma lower_change {A : ℝ → ℝ} (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hb : 0 ≤ b) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    -(a * pair g (fun y => potential a r x y*(infiniteTest a r x y*A y))) ≤
      weighted a r (infiniteTest a r x) f g A (bgChange b D) := by
  let V := infiniteTest a r x
  have hv := infinite_data ha hr x
  have hf := first_weighted S ha hv hA hAn hVA
  have hi := weighted_cross S ha hv hD hA hAn hVA
  have eq : scaledField a V f g A (bgChange b D) = -scaledField a V f g A bgFirst +
      (fun u => b * scaledField a V f g A (cross D) u) := by
    funext u
    simp only [Pi.add_apply,Pi.neg_apply,scaledField,field,bgChange,bgFirst,tilt,levyFirst,cross]
    ring
  have hc := cross_weighted_le S ha hr hD hA hAn hVA
  have he := first_weighted_eq S ha hr hA hAn hVA
  have hk : weighted a r V f g A (bgChange b D) = -weighted a r V f g A bgFirst +
      b * weighted a r V f g A (cross D) := by
    unfold weighted
    rw [eq,integral_add' hf.neg (hi.const_mul b),integral_neg',integral_const_mul]
    ring
  rw [he] at hk
  rw [hk]
  exact le_add_of_nonneg_right (mul_nonneg hb hc.1)

lemma y_lower (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hb : 0 ≤ b)
    (hD : 0 < D) (hφ : Data φ) (hm : BB (move a φ)) (x) :
    bar a r x g (killed a φ) ≤ yDrift a b D r x f g φ := by
  have hn (y) : 0 ≤ relative a r x φ y :=
    div_nonneg (hφ.nn _) ((spectral.1 a ha).positive _).le
  have hV : Data (fun y => infiniteTest a r x y * relative a r x φ y) := by
    simp only [rel_eq ha]
    exact zoom_data hφ hr _ _
  have he := lower_change S ha hr hb hD (rel_meas ha hφ.meas r x) hn hV
  simp only [rel_eq ha] at he
  rw [yDrift,jump_eq ha,killed_eq S.low ha hr hφ hm]
  unfold weighted at he
  linarith only [he]

lemma Tests.old_bound (H : Tests a d c B C K) (ha : a ∈ Ioo (1:ℝ) 2) (h M : ℝ) :
    ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
      |yDrift a b D r x f g (guardTest a d)| ≤ L := by
  have hd := guard_data ha H.guard.le
  have hg := guard_move_bb ha d
  have hp := killed_test_bb ha hd hg
  obtain ⟨K',hK⟩ := hp.bound
  refine ⟨max (h^(-p a)*K'*M) B,?_⟩
  intro D r x b f g U hb
  refine abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ?_,le_trans ?_ (le_max_right _ _)⟩
  · exact (abs_le.mp (U.bar_le hp hK)).1.trans (y_lower U.scene ha U.time hb.1 U.dpos hd hg x)
  · have hn : 0 ≤ bar a r x g (guardTest a d) :=
      integral_nonneg fun y => mul_nonneg (U.scene.low.nn y) ((zoom_data hd U.time a x).nn y)
    exact (H.decay U.scene U.time hb.2 U.gap U.dpos).trans
      (sub_le_self _ (mul_nonneg H.damping.le hn))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.lower_change
#print axioms StableHeat.Growth.Sampling.y_lower
#print axioms StableHeat.Growth.Sampling.Tests.old_bound

