import StableHeat.Jump.Power

/-! Elementary two-dimensional Euclidean geometry for the convex
approximation, including the zero vector. -/
noncomputable section
namespace StableHeat.Jump
open Real Set
variable {x b y c : ℝ}

def N (x b : ℝ) := √(x^2+b^2)
def nx (x b : ℝ) := x / N x b
def ny (x b : ℝ) := b / N x b
def proj (x b y c : ℝ) := nx x b*y + ny x b*c
def slack (x b y c : ℝ) := N y c - proj x b y c
def cost (b x : ℝ) := min (x^2/b) x

lemma N_nn (x b) : 0 ≤ N x b := sqrt_nonneg _
lemma N_pos (x) (hb : 0 < b) : 0 < N x b := by unfold N; positivity
lemma N_sq (x b) : N x b ^ 2 = x^2+b^2 := sq_sqrt (by positivity)
lemma abs_N₁ (x b) : |x| ≤ N x b := by
  rw [N,← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
lemma abs_N₂ (x b) : |b| ≤ N x b := by
  rw [N,← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
lemma N_le (x b) : N x b ≤ |x|+|b| := by
  apply (sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith only [sq_abs x,sq_abs b,mul_nonneg (abs_nonneg x) (abs_nonneg b)]⟩

lemma nx_le (x b) : |nx x b| ≤ 1 := by
  rcases (N_nn x b).eq_or_lt with h|h
  · simp [nx,← h]
  rw [nx,abs_div,abs_of_pos h,(div_le_one h)]
  exact abs_N₁ _ _
lemma ny_le (x b) : |ny x b| ≤ 1 := by
  rcases (N_nn x b).eq_or_lt with h|h
  · simp [ny,← h]
  rw [ny,abs_div,abs_of_pos h,div_le_one h]
  exact abs_N₂ _ _
lemma ny_nn (x) (hb : 0 ≤ b) : 0 ≤ ny x b := div_nonneg hb (N_nn _ _)
lemma normal (x) (hb : 0 < b) : nx x b ^ 2 + ny x b ^ 2 = 1 := by
  rw [nx,ny,div_pow,div_pow,← add_div,← N_sq,div_self (by have := N_pos x hb; positivity)]

lemma proj_self (x b) : proj x b x b = N x b := by
  rw [proj,nx,ny,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq,← N_sq,sq]
  rcases (N_nn x b).eq_or_lt with h|h
  · simp [← h]
  · exact mul_div_cancel_right₀ _ h.ne'

lemma orthogonal (x y c) (hb : 0 < b) :
    N y c ^ 2 - proj x b y c ^ 2 = (ny x b*y - nx x b*c)^2 := by
  rw [N_sq,proj]
  linear_combination -(y^2+c^2)*normal x hb

lemma proj_le (x b y c) : proj x b y c ≤ N y c := by
  rcases (N_nn x b).eq_or_lt with h|h
  · simp only [proj,nx,ny,← h,div_zero,zero_mul,zero_add]
    exact N_nn _ _
  have he : nx x b ^ 2 + ny x b ^ 2 = 1 := by
    rw [nx,ny,div_pow,div_pow,← add_div,← N_sq,div_self (by positivity)]
  have hn : proj x b y c ^ 2 ≤ N y c ^ 2 := by
    rw [N_sq,proj]
    linear_combination (y^2+c^2)*he + sq_nonneg (ny x b*y-nx x b*c)
  exact le_of_sq_le_sq hn (N_nn _ _)

lemma slack_nn (x b y c) : 0 ≤ slack x b y c := sub_nonneg.mpr (proj_le _ _ _ _)

@[simp] lemma slack_self (x b) : slack x b x b = 0 := sub_eq_zero.mpr (proj_self _ _).symm
lemma slack_inc (x b e j) :
    slack x b (x+e) (b+j) = N (x+e) (b+j)-N x b-proj x b e j := by
  have he := proj_self x b
  unfold slack proj at *
  linarith only [he]

lemma N_add (x b e j) : N (x+e) (b+j) ≤ N x b + N e j := by
  have h := proj_self (x+e) (b+j)
  have h₁ := proj_le (x+e) (b+j) x b
  have h₂ := proj_le (x+e) (b+j) e j
  unfold proj at *
  linarith only [h,h₁,h₂]

lemma N_sub (x b y c) : |N x b - N y c| ≤ N (x-y) (b-c) := by
  have h := N_add y c (x-y) (b-c)
  have k := N_add x b (y-x) (c-b)
  rw [show N (y-x) (c-b) = N (x-y) (b-c) by rw [N,N,sub_sq_comm y x,sub_sq_comm c b]] at k
  simp only [add_sub_cancel] at h k
  rw [abs_le]
  constructor <;> linarith

lemma slack_linear (x b e j) : slack x b (x+e) (b+j) ≤ 2*(|e|+|j|) := by
  rw [slack_inc]
  have hh := proj_le x b (-e) (-j)
  rw [proj,show N (-e) (-j) = N e j by simp [N]] at hh
  rw [proj]
  linarith only [N_add x b e j,N_le e j,hh]

lemma slack_quadratic (x b e j) : 2*N x b*slack x b (x+e) (b+j) ≤ e^2+j^2 := by
  have he := sq_nonneg (N (x+e) (b+j)-N x b)
  have hh : N x b*proj x b e j = x*e+b*j := by
    rcases (N_nn x b).eq_or_lt with h|h
    · have hx := (abs_nonpos_iff.mp ((abs_N₁ x b).trans h.ge))
      have hb := (abs_nonpos_iff.mp ((abs_N₂ x b).trans h.ge))
      rw [← h,zero_mul,hx,hb]; ring
    · rw [proj,nx,ny]; field_simp
  rw [slack_inc]
  linear_combination he + N_sq (x+e) (b+j) - N_sq x b - 2*hh

lemma midpoint (x b e j) :
    2*slack x b (x+e) (b+j) ≤ slack x b (x+2*e) b + slack x b x (b+2*j) := by
  have h := proj_self (x+e) (b+j)
  have h₁ := proj_le (x+e) (b+j) (x+2*e) b
  have h₂ := proj_le (x+e) (b+j) x (b+2*j)
  unfold slack proj at *
  linarith only [h,h₁,h₂]

end StableHeat.Jump
