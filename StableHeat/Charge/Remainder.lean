import StableHeat.Charge.Ratio

/-! Expanding a simultaneous jump. The linear part cancels against the two backward absorption equations. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma gap_step (hd : 0 < δ) (hD : 0 ≤ D) (x z) :
    gap δ (D+x*z) = gap δ D * (1+weight (slope δ D) x z) := by
  have he := gap_pos hd hD
  rw [weight,slope,mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ he.ne']
  unfold gap; rw [neg_add,exp_add]; ring

lemma tilt_step (_hb : Mode b) (hd : 0 < δ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hz : 0 ≤ z) (y r) :
    tilt δ b (D+x*z) (r+y*z) =
      tilt δ b D r * (exp (-(y*z)) * (1+gain b (weight (slope δ D) x z))) := by
  have hw := (weight_bd (slope_pos hd hD).le hx hz).1
  simp only [tilt,gap_step hd hD,neg_add,exp_add,gain,add_sub_cancel,
    mul_rpow (gap_pos hd hD).le (show 0 ≤ 1+weight (slope δ D) x z by linarith)]
  ring

lemma increment_algebra (b k x v y z : ℝ) :
    exp (-(y*z)) * (1+gain b (weight k x z)) - 1 - (b*k*(x*z)-y*z) =
      κ (y*z) - b*k*(κ ((v+x)*z)-κ (v*z)) - (charge b k v x z + extra b k v x y z) := by
  rw [charge,loss,extra]
  generalize gain b (weight k x z) = G
  simp only [κ,weight,add_mul,neg_add,exp_add]
  ring

open Jet (Tri Vec)
lemma remainder (hb : Mode b) (hd : 0 < δ) {q j : Vec Tri} (hD : 0 ≤ q 0)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (h₀ : j 0 = x*z) (h₂ : j 2 = y*z) (v) :
    (test δ b).rem q j = tilt δ b (q 0) (q 2) * (κ (y*z) -
      b*slope δ (q 0)*(κ ((v+x)*z)-κ (v*z)) -
      (charge b (slope δ (q 0)) v x z + extra b (slope δ (q 0)) v x y z)) := by
  rw [Jet.Test.rem,Jet.Test.diff,test_val,test_val,test_dir,Pi.add_apply,Pi.add_apply,h₀,h₂,
    tilt_step hb hd hD hx hz,← increment_algebra]
  ring

def left (F : SpaceTime) : Tri → SpaceTime := ![F,Ito.zero,Ito.zero]
def right (F H : SpaceTime) : Tri → SpaceTime := ![Ito.zero,F,H]
def offset (a : ℝ) (u v V : ℝ) := V * (root a u-root a v)
def base (a v V : ℝ) := V * root a v

lemma root_order (ha : 0 < a) (hv : 0 ≤ v) (hy : v ≤ y) : root a v ≤ root a y :=
  rpow_le_rpow hv hy (by positivity)
lemma offset_nn (ha : 0 < a) (hv : 0 ≤ v) (hy : v ≤ y) (hx : 0 ≤ x) :
    0 ≤ offset a y v x :=
  mul_nonneg hx (sub_nonneg.mpr (root_order ha hv hy))

def markValue (a b k u v V W : ℝ) :=
  W^a*v - V^a * (u-v) * (b*k) -
    (price a b k (base a v V) (offset a u v V) +
     fee a b k (base a v V) (offset a u v V) (base a v W))

lemma mark_eq (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hd : 0 < δ)
    {q : Vec Tri} (hD : 0 ≤ q 0) {j : ℝ → Vec Tri} {u V W : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ u) (hV : 0 ≤ V) (hW : V ≤ W)
    (h₀ : ∀ z, j z 0 = offset a u v V * z) (h₂ : ∀ z, j z 2 = base a v W * z) :
    (∫ z, (test δ b).rem q (j z) ∂nu a) =
      tilt δ b (q 0) (q 2) * markValue a b (slope δ (q 0)) u v V W := by
  let B := base a v V
  let X := offset a u v V
  let H := base a v W
  let K := slope δ (q 0)
  have hp : 0 ≤ B := mul_nonneg hV (root_nonneg _ hv)
  have hx : 0 ≤ X := offset_nn (zero_lt_one.trans ha.1) hv hu hV
  have hy : B ≤ H := mul_le_mul_of_nonneg_right hW (root_nonneg _ hv)
  have hk : 0 ≤ K := (slope_pos hd hD).le
  have hf := (fee_bound ha hb hk hp hx hy).1
  have hc := charge_int ha hb hk hp hx
  have hj := Ito.κ_int ha hp
  have hi := Ito.κ_int ha (add_nonneg hp hx)
  have hl := Ito.κ_int ha (hp.trans hy)
  have hm (t : ℝ) (ht : 0 ≤ t) : (∫ z, κ (t*z) ∂nu a) = t^a := Levy.laplace ha ht
  have ee : B+X = base a u V := by unfold B X base offset; ring
  have key {U G : ℝ} (hU : 0 ≤ U) (hG : 0 ≤ G) : (base a U G)^a = G^a*U := by
    rw [base,mul_rpow hG (root_nonneg _ hU),root_pow (zero_lt_one.trans ha.1) hU]
  refine (integral_congr_ae ((Levy.ae_pos a).mono fun z hz =>
    remainder hb hd hD hx hz.le (h₀ z) (h₂ z) B)).trans ?_
  change (∫ z, tilt δ b (q 0) (q 2) * (κ (H*z)- b*K*(κ ((B+X)*z)-κ (B*z)) -
    (charge b K B X z+extra b K B X H z)) ∂nu a) = _
  rw [integral_const_mul,integral_sub
      (f := fun z => κ (H*z)-b*K*(κ ((B+X)*z)-κ (B*z)))
      (g := fun z => charge b K B X z+extra b K B X H z)
      (hl.sub ((hi.sub hj).const_mul (b*K))) (hc.add hf),
    integral_add hc hf,integral_sub (g := fun z => b*K*(κ ((B+X)*z)-κ (B*z)))
      hl ((hi.sub hj).const_mul (b*K)),integral_const_mul,integral_sub hi hj,hm H (hp.trans hy),hm (B+X) (add_nonneg hp hx),
    hm B hp,ee,key (hv.trans hu) hV]
  change tilt δ b (q 0) (q 2) * ((base a v W)^a - b*K*(V^a*u-(base a v V)^a) - _) = _
  rw [key hv hV,key hv (hV.trans hW)]
  unfold markValue price fee
  dsimp only [B, X, H, K]
  ring

end StableHeat.Growth

