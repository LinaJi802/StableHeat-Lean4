import StableHeat.Restart.Seed

/-! The minimal nonnegative fixed point after a restart coincides with the original process. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


lemma carry_shift (hs : 0 ≤ s) (hp : s < p.1) (a d t x) :
    carry a d t x (rewind s p) = carry a d (s+t) x p := by
  have hh := hs.trans_lt hp
  simp only [carry,rewind,sub_pos.mpr hp,hh,true_and,show p.1-s < t ↔ p.1 < s+t by constructor <;> intro h <;> linarith,show t-(p.1-s) = s+t-p.1 by ring]

def laterPart (a d s t x : ℝ) (V : Values) (ω : World) :=
  ∫⁻ p in later s, carry a d (s+t) x p * pay a d V ω p ∂N ω

namespace Continuation
variable (R : Continuation a d μ ω s ν ϖ)
include R

lemma next (hv : Borel V) (t x) :
    action a d ν V ϖ t x = seed a d ν t x +
      ∫⁻ p in later s, carry a d (s+t) x p * jump a d p.2.2 (V ϖ (p.1-s) p.2.1) ∂N ω := by
  have hm : Measurable (fun p => carry a d t x p * pay a d V ϖ p) :=
    (mcarry _ _ measurable_const measurable_const measurable_id').mul
      (mpay _ _ hv measurable_const measurable_id')
  rw [action,R.tail,recent,lintegral_map hm (rewind_meas s)]
  congr 1
  refine setLIntegral_congr_fun (later_meas _) fun p hp => ?_
  rw [carry_shift R.hs ((later_iff s p).mp hp)]
  rfl

lemma full (ht : 0 < t) (x) :
    limit a d μ ω (s+t) x = seed a d ν t x + laterPart a d s t x (limit a d μ) ω := by
  have he := congrFun (congrFun (congrFun (fixed R.ha d μ) ω) (s+t)) x
  refine he.symm.trans ?_
  rw [action,R.seed_eq ht,laterPart,add_assoc,add_comm (∫⁻ p in (later s)ᶜ, _ ∂N ω)]
  exact congrArg (_ + ·) (lintegral_add_compl _ (later_meas s)).symm

lemma lower (ht : 0 < t) (x) :
    limit a d ν ϖ t x ≤ limit a d μ ω (s+t) x := by
  apply iSup_le
  intro n
  induction n generalizing t x with
  | zero => exact bot_le
  | succ n ih =>
    rw [iterate,R.next (miter ..),R.full ht,laterPart]
    refine add_le_add le_rfl (setLIntegral_mono' (later_meas _) fun p hp => ?_)
    apply mul_le_mul_right
    apply jump_mono R.ha
    simpa only [add_sub_cancel] using ih (sub_pos.mpr ((later_iff s p).mp hp)) p.2.1

lemma upper (ht : 0 < t) (x) :
    limit a d μ ω (s+t) x ≤ limit a d ν ϖ t x := by
  apply iSup_le
  intro n
  induction n generalizing t x with
  | zero => exact bot_le
  | succ n ih =>
    have he := congrFun (congrFun (congrFun (fixed R.ha d ν) ϖ) t) x
    refine le_trans ?_ he.le
    rw [iterate,action,R.next (mlimit ..),R.seed_eq ht,
      ← lintegral_add_compl _ (later_meas s),add_comm (∫⁻ p in later s, _ ∂N ω),← add_assoc]
    refine add_le_add (add_le_add le_rfl (lintegral_mono fun p => ?_))
      (setLIntegral_mono' (later_meas _) fun p hp => ?_)
    · exact mul_le_mul_right (jump_mono R.ha d p.2.2 (le_iSup
        (fun n => iterate a d μ n ω p.1 p.2.1) n)) _
    · apply mul_le_mul_right
      apply jump_mono R.ha
      have hn := sub_pos.mpr ((later_iff s p).mp hp)
      simpa only [add_sub_cancel] using ih hn p.2.1

lemma limit_eq (ht : 0 < t) (x) : limit a d μ ω (s+t) x = limit a d ν ϖ t x :=
  le_antisymm (R.upper ht _) (R.lower ht _)

lemma density_eq (ht : 0 < t) (x) : density a d μ (s+t) ω x = density a d ν t ϖ x :=
  congrArg ENNReal.toReal (R.limit_eq ht _)

lemma bill_eq (hp : s < p.1) : bill a d ν ϖ (rewind s p) = bill a d μ ω p := by
  simp only [bill,pay,rewind,← R.limit_eq (sub_pos.mpr hp),add_sub_cancel]

end Continuation
end StableHeat.Cut
