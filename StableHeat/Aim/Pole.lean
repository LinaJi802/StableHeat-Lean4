import StableHeat.Aim.Choose

/-! The exact backward solution and the initial unmodified weight. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def cone (a T x : ℝ) : SpaceTime := fun t => infiniteTest a (T-t) x
def baseWeight (I : Ω → ℝ) (S : ℝ) (K : Ω × ℝ → ℝ) (w : Ω × ℝ) :=
  I w.1 * live S K w

lemma cone_flow (ha : a ∈ Ioo (1:ℝ) 2) (x) (ht : t < T) :
    Absorbs a t (cone a T x) := by
  obtain ⟨E⟩ := Lambda_ground ha
  refine ⟨profile_meas ha (measurable_const.sub measurable_fst) measurable_const measurable_snd,
    _,(Geometric.inputs ha E (sub_pos.mpr ht) x).fst,fun r hr => ?_⟩
  funext y
  simp only [cone,Geometric.offset,Geometric.V,Geometric.shape,infiniteTest,
    max_eq_left (sub_nonneg.mpr hr.2),show t-r+(T-t) = T-r by ring]

lemma pole_max (ha : a ∈ Ioo (1:ℝ) 2) (ht : t < T) (x y) :
    cone a T x t y ≤ (T-t)^(-p a) * StableHeat.F a 0 := by
  rw [cone,infiniteTest,F_eq ha]
  exact mul_le_mul_of_nonneg_left
    ((Shooting.canonical a ha).le_center (Shooting.canonical_even ha) _)
    (rpow_nonneg (sub_nonneg.mpr ht.le) _)

lemma Meter.baseAct (k : Meter P ℱ S T K) (hp : Stake P ℱ S I) :
    Action P ℱ S T (baseWeight I S K) (fun w => -K w) := by
  obtain ⟨_,hb⟩ := hp.bound
  simpa only [Pi.zero_apply,zero_add] using!
    (Action.of_const P ℱ S T hp.read hb).mul (Action.kill k) k.le

lemma Meter.base (k : Meter P ℱ S (S+h) K) (H : Twin N μ η X Y u u')
    (hp : Stake P ℱ S I) (hS : 0 ≤ S) (hs : S ≤ s) (hst : s ≤ t)
    (ht : t ≤ S+h) (hu : S+h ≤ 1) (hT : t < T) (hd : 0 < δ) (x) :
    Book H s t δ 1 (cone a T x) (baseWeight I S K) K := by
  refine ⟨hS.trans hs,hst,ht.trans hu,hd,.inl rfl,cone_flow H.ha x hT,?_,
    hp.nn.mono fun _ hw _ _ => mul_nonneg hw (exp_pos _).le,ae_mono (clock_sub P hs ht) k.nn⟩
  simpa only [cost,no_cost,zero_sub] using (k.baseAct hp).on hs hst ht

structure Focus (S h ξ T x : ℝ) : Prop where
  lower : h/2 ≤ T-S
  upper : T ≤ S+h
  center : |x-ξ| ≤ √h

structure Selected (P : Measure Ω) (a δ S h ε T x : ℝ) (I : Ω → ℝ) (K : Ω × ℝ → ℝ)
    (u v : Density Ω) : Prop where
  bound : ∀ s t, S ≤ s → s ≤ t → t < T → ∀ D : ℝ, 0 < D →
    (∀ r ∈ Ioc s t, (T-r)/h ≤ D) →
    Budget (clock P s t)
      (fun w => holding (baseWeight I S K) δ 1 (cone a T x) (cone a T x) u v w * K w)
      (D^(9/25:ℝ) * ε)

end StableHeat.Growth
