import StableHeat.Mixing.Minor

/-! Dyadic contraction modulo the ground state. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


namespace Frame
variable (Q : Frame a)

def tube (ξ : ℝ) (s x : ℝ) := Q.H s x + ξ*wide (Lambda a) s x

lemma tube_pos (hε : 0 < ε) (hs : 0 < s) (x) : 0 < Q.tube ε s x :=
  add_pos (Q.pos hs x) (mul_pos hε (bell_pos _ _ hs _))
lemma tube_le (hs : 0 < s) (ε x) : Q.tube ε s x ≤ (Q.A+ε)*wide (Lambda a) s x := by
  rw [tube,add_mul]
  exact add_le_add (Q.H_wide hs x) le_rfl

lemma improve (R : ℝ) : ∃ k > 0, ∀ {s : ℝ} {u : SpaceTime}, 0 < s →
    Killed s (2*s) (potential a) u → ∀ D ≥ 0, ∀ δ ≥ 0,
    (∀ y, u s y ≤ D * Q.H s y + δ * wide (Lambda a) s y) → P (s/2) (u s) 0 ≤ 0 →
    ∀ x, |x/√(2*s)| ≤ R → u (2*s) x ≤ (1-k)*D*Q.H (2*s) x + δ * P (2*s-s) (wide (Lambda a) s) x := by
  obtain ⟨k,hk,he⟩ := Q.minorization R
  refine ⟨k,hk,?_⟩
  intro s u hs hu D hD δ hδ h₀ h₁ x hx
  have hst : s ≤ 2*s := by linarith
  let g := fun y => δ * wide (Lambda a) s y
  let f := fun y => (D * Q.H s y - u s y) + g y
  have hg : Data g := ⟨(wide_bb _ hs).scale _,fun y =>
    mul_nonneg hδ (bell_pos _ _ hs _).le⟩
  have hb := hu.seg.bb _ (left_mem_Icc.mpr hst)
  have hf : Data f :=
    ⟨(((Q.bb hs).scale _).sub hb).add hg.toBB,fun y => by unfold f g; linarith [h₀ y]⟩
  have hp : D * P (s/2) (Q.H s) 0 ≤ P (s/2) f 0 := by
    unfold f
    rw [P_add (((Q.bb hs).scale _).sub hb) hg.toBB,P_sub ((Q.bb hs).scale _) hb,P_scale]
    linarith only [P_nonneg hg.nn (s/2) 0,h₁]
  have hh := he s hs D hD f hf hp x hx
  have hw : ∀ r ∈ Icc s (2*s), ∀ y, potential a r y ≤ StableHeat.W a 0 / s := by
    intro r hr y
    exact (div_le_div_of_nonneg_left (Q.W_pos (y/√r)).le hs hr.1).trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (Q.W_bd.bound _)) hs.le)
  have hl := heat_floor (((Q.eig hs hst).scale hs D).sub hu) hs hst (Q.rate hs _) hw hf hg
    (fun y => by unfold f; simp) x
  rw [show StableHeat.W a 0 / s*(2*s-s) = StableHeat.W a 0 by field_simp; ring] at hl
  unfold g at hl
  rw [P_scale (f := wide (Lambda a) s)] at hl
  linarith only [hl,hh]

lemma squeeze : ∃ ξ > 0, ∃ σ ∈ Ioo (0:ℝ) 1, ∀ {s : ℝ} {u : SpaceTime}, 0 < s →
    Killed s (2*s) (potential a) u → ∀ D ≥ 0, (∀ y, |u s y| ≤ D * Q.tube ξ s y) →
    P (s/2) (u s) 0 ≤ 0 →
    ∀ x, |u (2*s) x + σ*D*Q.H (2*s) x| ≤ (1-σ/2)*D*Q.tube ξ (2*s) x := by
  obtain ⟨C,hC,hc⟩ := Q.drift
  obtain ⟨R,hR,hr⟩ := Q.tail (16*(C+1)) (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨k,hk,h⟩ := Q.improve R
  let σ := min (k/4) (1/4)
  let ξ := σ / (4*(C+1))
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ' : σ ≤ 1/4 := min_le_right _ _
  have hσ'' : σ ≤ k/4 := min_le_left _ _
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : ξ*(4*(C+1)) = σ := div_mul_cancel₀ _ (by positivity)
  have he' : ξ*C ≤ σ/4 := by linarith
  refine ⟨ξ,hξ,σ,⟨hσ,by linarith⟩,?_⟩
  intro s u hs hu D hD h₀ h₁ x
  have hp : 0 < 2*s := by linarith
  have hst : s ≤ 2*s := by linarith
  have hB := mul_nonneg hD (Q.pos hp x).le
  have hJ := mul_nonneg (mul_nonneg hD hξ.le)
    (show 0 ≤ wide (Lambda a) (2*s) x from (bell_pos _ _ hp _).le)
  have hlow := mul_le_mul_of_nonneg_right he' hB
  have hsmall := mul_le_mul_of_nonneg_right hσ' hJ
  have hdist := mul_le_mul_of_nonneg_left (hc _ hs x) (mul_nonneg hD hξ.le)
  have hinit (y) : |u s y| ≤ D*Q.H s y + D*ξ*wide (Lambda a) s y := by
    simpa only [tube,mul_add,mul_assoc] using h₀ y
  have hinit' (y) := (le_abs_self _).trans (hinit y)
  rw [abs_le',tube]
  constructor
  · rcases le_total |x/√(2*s)| R with hx|hx
    · have high := h hs hu D hD _ (mul_nonneg hD hξ.le) hinit' h₁ x hx
      linarith only [high,hdist,hlow,hsmall,hJ,mul_le_mul_of_nonneg_right hσ'' hB,
        mul_nonneg hσ.le hB]
    · have high := Q.upper_step hu hs hst (mul_nonneg hD hξ.le) hinit' x
      have ho := mul_le_mul_of_nonneg_left (hr _ hp _ hx) (mul_nonneg hD hξ.le)
      have he'' := congrArg (fun z => z * (D * Q.H (2*s) x)) he
      linarith only [high,hdist,hlow,hsmall,hJ,ho,he'',mul_nonneg hσ.le hB]
  · have low := Q.upper_step (hu.scale hs (-1)) hs hst (C := D) (mul_nonneg hD hξ.le)
      (fun y => by simpa using (neg_le_abs _).trans (hinit y)) x
    linarith only [low,hdist,hlow,hsmall,hJ,mul_nonneg hσ.le hB]

lemma contract : ∃ ξ > 0, ∃ κ ∈ Ioo (0:ℝ) 1, ∀ {s : ℝ} {u : SpaceTime}, 0 < s →
    Killed s (2*s) (potential a) u → ∀ D ≥ 0, (∀ y, |u s y| ≤ D * Q.tube ξ s y) →
    ∃ c, ∀ x, |u (2*s) x - c*Q.H (2*s) x| ≤ κ*D*Q.tube ξ (2*s) x := by
  obtain ⟨ξ,hξ,σ,hσ,h⟩ := Q.squeeze
  refine ⟨ξ,hξ,1-σ/2,⟨by linarith [hσ.2],by linarith [hσ.1]⟩,?_⟩
  intro s u hs hu D hD h₀
  rcases le_total (P (s/2) (u s) 0) 0 with e|e
  · exact ⟨-(σ*D),fun x => by simpa only [neg_mul,sub_neg_eq_add] using h hs hu D hD h₀ e x⟩
  · have e' : P (s/2) (fun x => -1 * u s x) 0 ≤ 0 := by rw [P_scale]; linarith
    have he := h hs (hu.scale hs (-1)) D hD (by simpa using h₀) e'
    refine ⟨σ*D,fun x => ?_⟩
    rw [← abs_neg,show -(u (2*s) x - σ*D*Q.H (2*s) x) =
      -1*u (2*s) x + σ*D*Q.H (2*s) x by ring]
    exact he x

end Frame
end StableHeat.Mix
