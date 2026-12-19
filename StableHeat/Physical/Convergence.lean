import StableHeat.Physical.Cost

/-! Passage to the unbounded coordinates. No integrability beyond
a first moment of the endpoints and the jump cost is used here. -/
noncomputable section
namespace StableHeat
open Real Set Filter Topology MeasureTheory SPDE Jet Jump
namespace Jump.Tune
variable (q : Tune) {S : Type*} {l : Filter S} {x A e j : S → ℝ} {X U V W : ℝ}

lemma σ_lim (hA : Tendsto A l (𝓝 U)) (hu : 0 ≤ U) :
    Tendsto (fun n => q.σ (A n)) l (𝓝 (q.σ U)) :=
  (hA.const_mul _).div (hA.const_add _) (q.den hu).ne'

lemma φ_lim (hx : Tendsto x l (𝓝 X)) (hA : Tendsto A l (𝓝 U)) (hu : 0 ≤ U) :
    Tendsto (fun n => q.φ (x n) (A n)) l (𝓝 (q.φ X U)) := by
  have ht := q.σ_lim hA hu
  exact ((hx.pow 2).add (ht.pow 2)).sqrt.sub ht

lemma grad_lim (hx : Tendsto x l (𝓝 X)) (hA : Tendsto A l (𝓝 U))
    (he : Tendsto e l (𝓝 V)) (hj : Tendsto j l (𝓝 W)) (hu : 0 < U) :
    Tendsto (fun n => q.grad (x n) (A n) (e n) (j n)) l (𝓝 (q.grad X U V W)) := by
  have ht := q.σ_lim hA hu.le
  have hn : Tendsto (fun n => N (x n) (q.σ (A n))) l (𝓝 (N X (q.σ U))) :=
    ((hx.pow 2).add (ht.pow 2)).sqrt
  have hp := (N_pos X (q.σ_pos hu)).ne'
  have hs : Tendsto (fun n => q.slope (A n)) l (𝓝 (q.slope U)) :=
    tendsto_const_nhds.div ((hA.const_add q.B).pow 2) (sq_pos_of_pos (q.den hu.le)).ne'
  exact ((hx.div hn hp).mul he).add ((((ht.div hn hp).sub_const 1).mul hs).mul hj)

end Jump.Tune

namespace Physical
variable (q : Tune) {ε : ℝ}

lemma bounded_lim (he : 0 < ε) :
    Test.Converges (fun n => bounded q (mesh n) ε) (shifted q ε) := by
  constructor
  · intro x hx
    simp only [bounded,diff_val,shifted_val]
    exact q.φ_lim ((cut_lim false x).sub (cut_lim true x))
      (((cut_lim false x).add (cut_lim true x)).add_const ε) (add_nonneg
        (add_nonneg (hx false) (hx true)) he.le)
  · intro x hx j
    simp only [bounded,diff_dir,shifted_dir]
    exact q.grad_lim ((cut_lim false x).sub (cut_lim true x))
      (((cut_lim false x).add (cut_lim true x)).add_const ε)
      ((cut_dlim false x j).sub (cut_dlim true x j))
      ((cut_dlim false x j).add (cut_dlim true x j))
      (add_pos_of_nonneg_of_pos (add_nonneg (hx false) (hx true)) he)

def total (x : Vec Bool) := x false+x true
def signed (x : Vec Bool) := x false-x true
lemma total_nn {x : Vec Bool} (hx : 0 ≤ x) : 0 ≤ total x := add_nonneg (hx _) (hx _)
lemma signed_le {x : Vec Bool} (hx : 0 ≤ x) : |signed x| ≤ total x := sub_sum (hx _) (hx _)
lemma total_zero {x : Vec Bool} (hx : 0 ≤ x) (he : total x = 0) : x = 0 := by
  unfold total at he
  have hx₁ : 0 ≤ x false := hx _
  have hx₂ : 0 ≤ x true := hx _
  ext i; cases i <;> simp only [Pi.zero_apply] <;> linarith

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Sample Bool Ω W Z}

structure Aligned (S : Sample Bool Ω W Z) : Prop where
  valid : S.Valid
  drift : ∀ᵐ w ∂S.time, S.drift w = 0
  lo : Integrable (fun ω => total (S.left ω)) S.P
  hi : Integrable (fun ω => total (S.right ω)) S.P
  analytic : ∀ F, Generated F → S.Law F

lemma shifted_law (h : Aligned S) (he : 0 < ε) : S.Law (shifted q ε) := by
  have ht := bounded_lim q he
  refine Sample.Law.pass (p := fun n => bounded q (mesh n) ε)
    (fun n => h.analytic _ (bounded_gen q (mesh_pos n) he)) h.lo h.hi
    (integrable_zero W ℝ S.time) (h.valid.jumpInt.const_mul (remConst q ε))
    (fun n => h.valid.left.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => h.valid.right.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => ht.value _ hx) (h.valid.right.mono fun _ hx => ht.value _ hx)
    (h.valid.state.mono fun _ hx => ht.deriv _ hx _) ?_
  · filter_upwards [h.drift] with w hw
    simp [hw,bounded,diff_dir,cutoff,coordinate,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact bounded_rem q (mesh_small n) he hx hv
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact ht.remainder hx hv

end Physical
end StableHeat
