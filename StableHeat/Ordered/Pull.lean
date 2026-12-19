import StableHeat.Ordered.Fade

/-! Pulling the exponential algebra back along a difference of ordered coordinates. -/
noncomputable section
namespace StableHeat.Jet
open Real Filter Topology Poisson Set MeasureTheory
abbrev Tri := Fin 3
variable {x j l : Vec Tri} {δ C : ℝ} {F : Test Tri}


def apart (x : Vec Tri) : Vec Tri := ![x 0-x 1,x 1,x 2]
def pull (F : Test Tri) : Test Tri :=
  ⟨fun x => F.val (apart x),fun x j => F.dir (apart x) (apart j)⟩

lemma apart_add (x j) : apart (x+j) = apart x + apart j := by
  funext i; fin_cases i <;> simp [apart]; ring

lemma apart_bound (x : Vec Tri) : ‖apart x‖ ≤ 2*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h (n) := vec_bound x n
  rw [Real.norm_eq_abs,two_mul]
  fin_cases i
  · exact (abs_sub _ _).trans (add_le_add (h 0) (h 1))
  · exact (h 1).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (h 2).trans (le_add_of_nonneg_right (norm_nonneg _))

lemma pull_rem (F : Test Tri) (x j) : (pull F).rem x j = F.rem (apart x) (apart j) := by
  simp only [pull,Test.rem,Test.diff,apart_add]

def second (l : Vec Tri) : Vec Tri := ![0,l 0,0]

lemma pull_gen (h : 0 < δ) (hl : 0 ≤ l) :
    Generated (pull (fade δ (second l)*expon l)) := by
  have hm : 0 ≤ second l := by intro i; fin_cases i <;> simp [second]; exact hl 0
  have hn := ((Generated.const δ).add (Generated.base hm)).inv h (fun x _ =>
    le_add_of_nonneg_right (exp_pos _).le)
  have hs (x : Vec Tri) : dot (second l) (apart x) = dot (second l) x := by
    simp [dot,Fin.sum_univ_succ,apart,second]
  have ht (x : Vec Tri) : dot l x = dot (second l) x + dot l (apart x) := by
    simp [dot,Fin.sum_univ_succ,apart,second]; ring
  have he (x : Vec Tri) : exp (-dot l x) =
      exp (-dot (second l) x) * exp (-dot l (apart x)) := by
    rw [ht x,neg_add,exp_add]
  refine ((Generated.base hl).mul hn).congr (fun x _ => ?_) (fun x _ j => ?_)
  · simp only [pull,Test.mul_val,Test.add_val,Test.const_val,inverse,fade,frac,expon,hs,he x]
    ring
  · simp only [pull,Test.mul_dir,Test.mul_val,Test.add_dir,Test.const_dir,Test.add_val,
      Test.const_val,inverse,fade,frac,expon,hs,he x,ht j]
    field_simp
    ring

variable {Ω W J : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace J]
  {S : Sample Tri Ω W J}

structure Nested (S : Sample Tri Ω W J) : Prop where
  left : ∀ᵐ ω ∂S.P, 0 ≤ apart (S.left ω)
  right : ∀ᵐ ω ∂S.P, 0 ≤ apart (S.right ω)
  state : ∀ᵐ w ∂S.time, 0 ≤ apart (S.state w)
  pre : ∀ᵐ z ∂S.marks, 0 ≤ apart (S.pre z)
  jump : ∀ᵐ z ∂S.marks, 0 ≤ apart (S.jump z)

lemma Nested.pass (hv : S.Valid) (hs : Nested S) {p : ℕ → Test Tri}
    (h : ∀ n, S.Law (pull (p n))) (hb : ∀ n, Bound C (p n)) (hl : Test.Converges p F) :
    S.Law (pull F) := by
  let _ := hv.finite
  refine Sample.Law.pass h (integrable_const C) (integrable_const C)
    (hv.driftInt.const_mul (C*2)) (hv.jumpInt.const_mul (C*(2+2^2)))
    (fun n => hs.left.mono fun _ hw => (hb n).val _ hw)
    (fun n => hs.right.mono fun _ hw => (hb n).val _ hw) (fun n => ?_) (fun n => ?_)
    (hs.left.mono fun _ hw => hl.value _ hw) (hs.right.mono fun _ hw => hl.value _ hw)
    (hs.state.mono fun _ hw => hl.deriv _ hw _) ?_
  · filter_upwards [hs.state] with w hw
    rw [mul_assoc]
    exact ((hb n).dir _ hw _).trans (mul_le_mul_of_nonneg_left (apart_bound _) (hb n).nn)
  · filter_upwards [hs.pre,hs.jump] with z hx hj
    rw [pull_rem,mul_assoc]
    exact ((hb n).rem _ hx _ hj).trans (mul_le_mul_of_nonneg_left
      ((cost_mono (norm_nonneg _) (apart_bound _)).trans
        (cost_scale (norm_nonneg _) (by norm_num))) (hb n).nn)
  · filter_upwards [hs.pre,hs.jump] with z hx hj
    simp only [pull_rem]
    exact hl.remainder hx hj

theorem Nested.law (hv : S.Valid) (hs : Nested S)
    (he : ∀ G, Generated G → S.Law G) (hf : Generated F) : S.Law (pull F) := by
  induction hf with
  | @base q hl =>
    obtain ⟨K,hK⟩ := expon_bound hl
    have hm : 0 ≤ second q := by
      intro i; fin_cases i <;> simp [second]; exact hl 0
    exact Nested.pass hv hs (fun n => he _ (pull_gen (δ := ((n:ℝ)+1)⁻¹) (by positivity) hl))
      (fun n => (fade_bound (by positivity) hm).mul hK) (fade_limit _ _)
  | add _ _ ih ik => exact ih.add ik
  | scale c _ ih => exact ih.scale c
  | limit _ hb hl ih => exact Nested.pass hv hs ih hb hl

end StableHeat.Jet
