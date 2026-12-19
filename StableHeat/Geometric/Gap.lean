import StableHeat.Jet.Functions

/-!
# The exact concavity loss of the geometric mean

The squared form is nonnegative. At a zero denominator we use zero,
which is the lower semicontinuous choice needed for Fatou's lemma.
-/
noncomputable section
namespace StableHeat.Geometric
open Real Set Filter Topology
variable {x y u v : ℝ}

def slope (x y : ℝ) := √y / (2*√x)
def gap (x y u v : ℝ) := (√y*√u - √x*√v)^2 / (2*√x*√y)

lemma slope_nn (x y) : 0 ≤ slope x y := by unfold slope; positivity
lemma gap_nn (x y u v) : 0 ≤ gap x y u v := by unfold gap; positivity
@[simp] lemma gap_zero_l (y u v) : gap 0 y u v = 0 := by simp [gap]
@[simp] lemma gap_zero_r (x u v) : gap x 0 u v = 0 := by simp [gap]

lemma gap_eq (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gap x y u v = slope x y * u + slope y x * v - √u*√v := by
  have hx' := Real.sqrt_pos.mpr hx
  have hy' := Real.sqrt_pos.mpr hy
  unfold gap slope
  field_simp
  nlinarith only [congrArg (fun w => (√y)^2*w) (Real.sq_sqrt hu),
    congrArg (fun w => (√x)^2*w) (Real.sq_sqrt hv)]

lemma slope_sum (hx : 0 < x) (hy : 0 < y) :
    slope x y * x + slope y x * y = √x*√y := by
  have he := gap_eq hx hy hx.le hy.le
  rw [gap,mul_comm (√y),sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at he
  linarith

lemma gap_ratio (hx : 0 < x) (hy : 0 < y) :
    2 * gap x y (x*u) (y*v) = √x*√y*(√u-√v)^2 := by
  have hx' := Real.sqrt_pos.mpr hx
  have hy' := Real.sqrt_pos.mpr hy
  rw [gap,Real.sqrt_mul hx.le,Real.sqrt_mul hy.le]
  field_simp

lemma gap_limit {X Y U V : ℕ → ℝ} (hx : 0 < x) (hy : 0 < y)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => gap (X n) (Y n) (U n) (V n)) atTop (𝓝 (gap x y u v)) :=
  (((hY.sqrt.mul hU.sqrt).sub (hX.sqrt.mul hV.sqrt)).pow 2).div
    ((hX.sqrt.const_mul 2).mul hY.sqrt) (by positivity)

variable {ι : Type*} {F G : Jet.Test ι} {ε : ℝ} {z j : Jet.Vec ι}

def geom (F G : Jet.Test ι) := Jet.radical F * Jet.radical G
def loss (F G : Jet.Test ι) (z j : Jet.Vec ι) :=
  gap (F.val z) (G.val z) (F.val (z+j)) (G.val (z+j))

lemma geom_val (F G : Jet.Test ι) (z) : (geom F G).val z = √(F.val z)*√(G.val z) := rfl

lemma geom_dir (F G : Jet.Test ι) (z j) :
    (geom F G).dir z j = slope (F.val z) (G.val z)*F.dir z j +
      slope (G.val z) (F.val z)*G.dir z j := by
  simp only [geom,Jet.Test.mul_dir,Jet.radical,slope,div_eq_mul_inv]; ring

lemma geom_rem (hf : 0 < F.val z) (hg : 0 < G.val z)
    (hf' : 0 ≤ F.val (z+j)) (hg' : 0 ≤ G.val (z+j)) :
    loss F G z j =
      slope (F.val z) (G.val z)*F.rem z j + slope (G.val z) (F.val z)*G.rem z j -
        (geom F G).rem z j := by
  rw [loss,gap_eq hf hg hf' hg']
  simp only [Jet.Test.rem,Jet.Test.diff,geom_val,geom_dir]
  linarith only [slope_sum hf hg]

lemma generated [Fintype ι] (hF : Jet.Generated F) (hG : Jet.Generated G)
    (he : 0 < ε) (hf : ∀ x, 0 ≤ x → ε ≤ F.val x)
    (hg : ∀ x, 0 ≤ x → ε ≤ G.val x) : Jet.Generated (geom F G) :=
  (hF.sqrt he hf).mul (hG.sqrt he hg)

end StableHeat.Geometric
