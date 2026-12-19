import StableHeat.Mixing.Gauss

/-! Gaussian semigroup characterization of the gap above the lowest eigenvalue. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


/-- Uniform exponential decay on the Gaussian Hilbert space modulo the
ground state. The time variable of the normalized operator is log(t/s).
The lower cutoff on time only concerns a bounded time interval. -/
def GaussianDecay (Q : Frame a) (d : ℝ) :=
  ∃ C > 0, ∀ {s t : ℝ} {u : SpaceTime}, 0 < s → 4*s ≤ t → Killed s t (potential a) u →
    ∀ D > 0, Ball (Lambda a) s (u s) D →
      ∃ c, Ball (Lambda a) t (fun y => u t y - c * Q.H t y) (C*(s/t)^d*D)

lemma Decay.gaussian {Q : Frame a} (h : Decay Q d) : GaussianDecay Q d := by
  obtain ⟨C,hC,h⟩ := h
  have hb := boost_pos (Lambda a)
  have hc := coeff_pos
  refine ⟨coeff*C*4^d*boost (Lambda a),by positivity,?_⟩
  intro s t u hs hst hu D hD h₀
  have h₁ : s ≤ 4*s := by linarith
  have ht := (show 0 < 4*s by positivity).trans_le hst
  obtain ⟨c,he⟩ := h (by positivity : 0 < 4*s) hst (hu.restrict h₁ le_rfl)
    _ (mul_pos hb hD) (Q.smooth (hu.restrict le_rfl hst) hs h₀ hD)
  refine ⟨c,?_⟩
  have hm := (hu.seg.bb _ (right_mem_Icc.mpr (h₁.trans hst))).meas.sub ((Q.bb ht).meas.const_mul c)
  have hp := ball_of_bound hm ht he
  rw [mul_div_assoc,mul_rpow (by norm_num) (by positivity)] at hp
  convert hp using 1
  ring

lemma Frame.signed (Q : Frame a) :
    ∃ B > 0, ∀ {s t : ℝ} {u : SpaceTime}, 0 < s → s ≤ t → Killed s t (potential a) u →
      ∀ D ≥ 0, (∀ y, |u s y| ≤ D * wide (Lambda a) s y) →
        ∀ x, |u t x| ≤ B * D * wide (Lambda a) t x := by
  obtain ⟨B,hB,h⟩ := Q.upper_all
  refine ⟨B,hB,?_⟩
  intro s t u hs ht hu D hD h₀ x
  rw [abs_le']
  refine ⟨h hs ht hu _ hD (fun y => (le_abs_self _).trans (h₀ y)) _,?_⟩
  simpa only [neg_one_mul] using h hs ht (hu.scale hs (-1)) D hD
    (fun y => by simpa using (neg_le_abs _).trans (h₀ y)) x

lemma GaussianDecay.uniform {Q : Frame a} (h : GaussianDecay Q d) (hd : 0 ≤ d) :
    Decay Q d := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,h'⟩ := Q.signed
  have hb := boost_pos (Lambda a)
  have hc := coeff_pos
  let M := boost (Lambda a)*C*4^d*coeff
  have hM : 0 < M := by unfold M; positivity
  refine ⟨max M (B*16^d),lt_max_of_lt_left hM,?_⟩
  intro s t u hs hst hu D hD h₀
  have ht := hs.trans_le hst
  rcases le_total (4*s) (t/4) with he|he
  · have hp : 0 < t/4 := by positivity
    have ht' : t/4 ≤ t := by linarith
    have h₁ := ball_of_bound (hu.seg.bb _ (left_mem_Icc.mpr hst)).meas hs h₀
    obtain ⟨c,hc'⟩ := h hs he (hu.restrict le_rfl ht') _ (mul_pos hc hD) h₁
    have hv := (hu.restrict (show s ≤ t/4 by linarith) le_rfl).sub
      ((Q.eig hp ht').scale hp c)
    have h₁' : 4*(t/4) = t := by ring
    have hv' : Killed (t/4) (4*(t/4)) (potential a) (fun r y => u r y - c*Q.H r y) := by
      rwa [h₁']
    have hd' := Q.smooth hv' hp hc' (by positivity)
    rw [h₁',show s/(t/4) = 4*(s/t) by ring,mul_rpow (by norm_num) (by positivity)] at hd'
    refine near.mono ⟨c,hd'⟩ ht ?_
    rw [show boost (Lambda a) * (C * (4^d * (s/t)^d) * (coeff*D)) = M*(s/t)^d*D by
      unfold M; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hD.le
  · have h₁ := one_le_rpow (show 1 ≤ 16*(s/t) by
      rw [← mul_div_assoc,le_div_iff₀ ht]; linarith) hd
    rw [mul_rpow (by norm_num) (by positivity)] at h₁
    have hh : near Q t (u t) (B*D) := ⟨0,fun x => by simpa using h' hs hst hu D hD.le h₀ x⟩
    apply hh.mono ht
    apply mul_le_mul_of_nonneg_right _ hD.le
    refine le_trans (le_mul_of_one_le_right hB.le h₁) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma Decay.slow {Q : Frame a} (h : Decay Q d) (he : b ≤ d) : Decay Q b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro s t u hs hst hu D hD h₀
  have ht := hs.trans_le hst
  apply (h hs hst hu D hD h₀).mono ht
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one ht).mpr hst) he) hC.le) hD.le

def exps (a : ℝ) := {d | d ∈ Icc (0:ℝ) 1 ∧ ∃ Q : Frame a, GaussianDecay Q d}

/-- Gap truncated at 1, defined by the exponential rate in Gaussian L². -/
def gap (a : ℝ) := sSup (exps a)
def θ (a : ℝ) := (a-1)*ρ a (Lambda a)
def omega (a : ℝ) := min (min 1 (θ a)) (gap a) / 6

lemma theta_range (ha : a ∈ Ioo (1:ℝ) 2) : θ a ∈ Ioo 0 1 := by
  have h := (rates ha).1
  have h' := (rates ha).2.1
  refine ⟨mul_pos (sub_pos.mpr ha.1) h,?_⟩
  unfold θ
  nlinarith [ha.2]

lemma gap_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < gap a := by
  obtain ⟨Q⟩ := frame ha
  obtain ⟨d,hd,h⟩ := Q.some_decay
  have he : 0 < min d 1 := by positivity
  refine he.trans_le (le_csSup ⟨1,fun _ hh => hh.1.2⟩
    ⟨⟨he.le,min_le_right _ _⟩,Q,(h.slow (min_le_left _ _)).gaussian⟩)

lemma omega_bounds (ha : a ∈ Ioo (1:ℝ) 2) :
    0 < omega a ∧ 3*omega a ≤ θ a ∧ 3*omega a < gap a ∧ 3*omega a < 1 := by
  have ht := (theta_range ha).1
  have hg := gap_pos ha
  have h : 0 < min (min 1 (θ a)) (gap a) := by positivity
  have hh := min_le_left (min 1 (θ a)) (gap a)
  have hh' := min_le_right (min 1 (θ a)) (gap a)
  unfold omega
  exact ⟨by positivity,by linarith [min_le_right (1:ℝ) (θ a)],by linarith,
    by linarith [min_le_left (1:ℝ) (θ a)]⟩

lemma mixing_rate (ha : a ∈ Ioo (1:ℝ) 2) : ∃ Q : Frame a, Decay Q (3*omega a) := by
  have hh : (exps a).Nonempty := by
    obtain ⟨Q⟩ := frame ha
    obtain ⟨d,hd,h⟩ := Q.some_decay
    exact ⟨0,⟨le_rfl,zero_le_one⟩,Q,(h.slow hd.le).gaussian⟩
  obtain ⟨d,⟨hd,Q,hQ⟩,he⟩ := exists_lt_of_lt_csSup hh (omega_bounds ha).2.2.1
  exact ⟨Q,(hQ.uniform hd.1).slow he.le⟩

end StableHeat.Mix
