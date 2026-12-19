import StableHeat.Ordered.Pull

/-! Regularised powers of the gap between two Laplace martingales. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


open Jet (Tri Vec Generated)
def Mode (b : ℝ) := b = 1 ∨ b = 7/8 ∨ b = 1/2
lemma Mode.pos (hb : Mode b) : 0 < b := by rcases hb with rfl|rfl|rfl <;> norm_num
lemma Mode.le (hb : Mode b) : b ≤ 1 := by rcases hb with rfl|rfl|rfl <;> norm_num

def gap (δ x : ℝ) := δ+(1-exp (-x))
def slope (δ x : ℝ) := exp (-x) / gap δ x
lemma gap_ge (hx : 0 ≤ x) (δ) : δ ≤ gap δ x :=
  le_add_of_nonneg_right (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
lemma gap_pos (hd : 0 < δ) (hx : 0 ≤ x) : 0 < gap δ x := hd.trans_le (gap_ge hx _)
lemma slope_pos (hd : 0 < δ) (hx : 0 ≤ x) : 0 < slope δ x :=
  div_pos (exp_pos _) (gap_pos hd hx)

def power (δ b : ℝ) : Jet.Test Tri :=
  ⟨fun x => gap δ (x 0)^b,fun x j => gap δ (x 0)^b * (b*slope δ (x 0)*j 0)⟩

lemma power_one (hd : 0 < δ) : Generated (power δ 1) := by
  refine ((Jet.Generated.const (δ+1)).sub
    (Jet.coordinate_generated (0 : Tri) (zero_le_one : (0:ℝ) ≤ 1))).congr
    (fun x _ => ?_) (fun x hx j => ?_)
  · simp [power,gap,Jet.coordinate,add_sub_assoc]
  · have he := gap_pos hd (show 0 ≤ x 0 from hx 0)
    simp [power,slope,Jet.coordinate]
    field_simp

lemma power_half (hd : 0 < δ) (hf : Generated (power δ b)) :
    Generated (power δ (b/2)) := by
  have hu (x : Vec Tri) (hx : 0 ≤ x) : 0 < gap δ (x 0) := gap_pos hd (hx 0)
  obtain ⟨A,hA,hp⟩ : ∃ A > 0, ∀ x : Vec Tri, 0 ≤ x → A ≤ (power δ b).val x := by
    have hmax (x : Vec Tri) : gap δ (x 0) ≤ δ+1 := add_le_add_right
      (sub_le_self _ (exp_pos _).le) _
    rcases le_total 0 b with he|he
    · exact ⟨δ^b,by positivity,fun _ hx => rpow_le_rpow hd.le (gap_ge (hx 0) _) he⟩
    exact ⟨(δ+1)^b,by positivity,fun x hx =>
      rpow_le_rpow_of_nonpos (hu x hx) (hmax x) he⟩
  refine (hf.sqrt hA hp).congr (fun x hx => ?_) (fun x hx j => ?_)
  · simp only [Jet.radical,power,sqrt_eq_rpow,← rpow_mul (hu x hx).le,div_eq_mul_one_div b 2]
  · have he := rpow_pos_of_pos (hu x hx) b
    have ht := sqrt_pos_of_pos he
    have heq : gap δ (x 0)^(b/2) = √(gap δ (x 0)^b) := by
      rw [sqrt_eq_rpow,← rpow_mul (hu x hx).le,div_eq_mul_one_div b 2]
    simp only [Jet.radical,power,heq]
    field_simp
    rw [sq_sqrt he.le]
    ring

lemma power_add (hd : 0 < δ) (hf : Generated (power δ b)) (hg : Generated (power δ c)) :
    Generated (power δ (b+c)) := by
  refine (hf.mul hg).congr (fun x hx => ?_) (fun x hx j => ?_)
  · exact (rpow_add (gap_pos hd (show 0 ≤ x 0 from hx 0)) _ _).symm
  · simp only [Jet.Test.mul_dir,power,rpow_add (gap_pos hd (show 0 ≤ x 0 from hx 0)) b c]
    ring

lemma power_gen (hd : 0 < δ) (hb : Mode b) : Generated (power δ b) := by
  have h₁ := power_one hd
  have h₂ := power_half hd h₁
  have h₃ := power_half hd h₂
  rcases hb with rfl|rfl|rfl
  · exact h₁
  · convert power_add hd h₂ (power_add hd h₃ (power_half hd h₃)) using 2
    norm_num
  · exact h₂

def test (δ b : ℝ) : Jet.Test Tri :=
  Jet.coordinate (2:Tri) 1 * power δ b
lemma test_gen (hd : 0 < δ) (hb : Mode b) : Generated (test δ b) :=
  (Jet.coordinate_generated _ zero_le_one).mul (power_gen hd hb)

def tilt (δ b D y : ℝ) := exp (-y) * gap δ D^b
lemma test_val (δ b) (x : Vec Tri) : (test δ b).val x = tilt δ b (x 0) (x 2) := by
  simp [test,Jet.coordinate,power,tilt]
lemma test_dir (δ b) (x j : Vec Tri) :
    (test δ b).dir x j = tilt δ b (x 0) (x 2) * (b*slope δ (x 0)*j 0 - j 2) := by
  simp only [test,Jet.Test.mul_dir,Jet.coordinate,power,tilt,one_mul]
  ring

end StableHeat.Growth
