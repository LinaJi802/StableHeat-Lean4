import StableHeat.Gap.Projection

/-! Sharp decay on the complement of the ground state. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


lemma powers (hr : 0 < r) (ht : 0 < t) (b d C : ℝ) :
    r^(2*b)*(C*r^(-d))^2 = t^(2*b)*((C*(r/t)^(b-d))*t^(-d))^2 := by
  have hr' : r^(2*b) = (r^b)^2 := by rw [two_mul,rpow_add hr,sq]
  have ht' : t^(2*b) = (t^b)^2 := by rw [two_mul,rpow_add ht,sq]
  rw [hr',ht',div_rpow hr.le ht.le,rpow_sub hr,rpow_sub ht,rpow_neg hr.le,rpow_neg ht.le]
  have h₁ := rpow_pos_of_pos hr d
  have h₂ := rpow_pos_of_pos ht b
  have h₃ := rpow_pos_of_pos ht d
  field_simp

lemma Family.ball {Q : Frame a} (H : Family Q s T u D) (hr : r ∈ Ioc s T) :
    ∃ c, Ball (Lambda a) T (fun y => u T y - c * Q.H T y)
      (coeff*D*(r/T)^(p a-Lambda a)) := by
  have hst := hr.1.le.trans hr.2
  have ht := H.hs.trans_le hst
  have hp := H.hs.trans hr.1
  have he := Ioc_subset_Icc_self hr
  have hw := right_mem_Icc.mpr hst
  let c := best Q u T
  have hk := H.subtract c hst
  refine ⟨c,(ball_iff ht (hk.meas hw)).mpr ⟨hk.mem hw,?_⟩⟩
  change normSq (state (shift Q u (best Q u T)) T) ≤ _
  rw [← H.minimize hw]
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos ht (2*p a))
  refine (H.contraction hr).trans ?_
  rw [← powers hp ht]
  have hr' := ((ball_iff hp (H.meas he)).mp (ball_of_bound (H.meas he) hp (H.bd r he))).2
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hr') (rpow_nonneg hp.le _)

theorem sharp_decay (Q : Frame a) : Decay Q (p a-Lambda a) := by
  obtain ⟨B,hB,h⟩ := Q.signed
  let d := p a-Lambda a
  have hd : 0 < d := sub_pos.mpr (Lambda_bounds Q.ha).2
  let C := boost (Lambda a)*coeff*B*8^d
  have hb := boost_pos (Lambda a)
  have hc := coeff_pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max C (B*8^d),lt_max_of_lt_left hC,?_⟩
  intro s t u hs hst hu D hD h₀
  have ht := hs.trans_le hst
  rcases le_total (2*s) (t/4) with he|he
  · have hp : 0 < t/4 := by positivity
    have ht' : t/4 ≤ t := by linarith
    have hs' : s ≤ t/4 := by linarith
    have H : Family Q s (t/4) u (B*D) :=
      ⟨hs,(mul_pos hB hD).le,hu.restrict le_rfl ht',fun r hr =>
        h hs hr.1 (hu.restrict le_rfl (hr.2.trans ht')) _ hD.le h₀⟩
    obtain ⟨c,hc'⟩ := H.ball (r := 2*s) ⟨by linarith,he⟩
    have hv := (hu.restrict hs' le_rfl).sub ((Q.eig hp ht').scale hp c)
    have h₁ : 4*(t/4) = t := by ring
    have hv' : Killed (t/4) (4*(t/4)) (Mix.potential a) (fun r y => u r y - c*Q.H r y) := by
      rwa [h₁]
    have hh := Q.smooth hv' hp hc' (by positivity)
    rw [h₁,show 2*s/(t/4) = 8*(s/t) by ring,mul_rpow (by norm_num) (by positivity)] at hh
    refine near.mono ⟨c,hh⟩ ht ?_
    rw [show boost (Lambda a) * (coeff * (B*D) * (8^(p a-Lambda a) * (s/t)^(p a-Lambda a))) =
      C*(s/t)^(p a-Lambda a)*D by unfold C d; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hD.le
  · have h₁ := one_le_rpow (show 1 ≤ 8*(s/t) by
      rw [← mul_div_assoc,le_div_iff₀ ht]; linarith) hd.le
    rw [mul_rpow (by norm_num) (by positivity)] at h₁
    have hh : Mix.near Q t (u t) (B*D) := ⟨0,fun x => by simpa using h hs hst hu D hD.le h₀ x⟩
    apply hh.mono ht
    apply mul_le_mul_of_nonneg_right _ hD.le
    refine le_trans (le_mul_of_one_le_right hB.le h₁) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem gap_lower (ha : a ∈ Ioo (1:ℝ) 2) : delta a ≤ gap a := by
  obtain ⟨Q⟩ := frame ha
  have he := delta_bounds ha
  have h : GaussianDecay Q (delta a) := by
    rw [delta_eq ha]; exact (sharp_decay Q).gaussian
  exact le_csSup (s := exps a) ⟨1,fun _ hh => hh.1.2⟩ ⟨⟨he.1.le,by linarith [he.2]⟩,Q,h⟩

end StableHeat.Gap

