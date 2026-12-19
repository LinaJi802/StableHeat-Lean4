import StableHeat.Chain.Likely

/-! Simultaneous bounds for accumulated deficits on every prefix of scales. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


def cushion (δ : ℝ) := prefixAllowance (scatter 11 decayStep) δ (1/50)

lemma cushion_nn (hd : 0 < δ) : 0 ≤ cushion δ := prefix_nn _ hd (by norm_num)

variable {B₀ : ℕ → ℝ} {D₁ : ℕ → ℝ → Ω → ℝ}

lemma watch_sum (hd : 0 < δ) (hk : d ≤ δ)
    (hw : ∀ i < J, Watch P ℱ (epoch J (i+1)) (grid (i+1)) d (B₀ i) (D₁ i))
    (hb : ∀ k ≤ J, ∑ i ∈ Finset.range k, (1-B₀ i) ≤ δ*k+C) :
    Likely P (1/50) (fun ω => ∀ k ≤ J,
      ∑ i ∈ Finset.range k, (1-D₁ i (epoch J (i+1)) ω) ≤ 3*δ*k+C+cushion δ) := by
  have hm (i) (hi : i < J) : Measurable (errorRow P ℱ D₁ J i) :=
    ((hw i hi).suffix_read (J := J) (j := i+1) le_rfl).mono (ℱ.le _) le_rfl
  have hi := (watch_array hw).likely hm hd (by norm_num : (0:ℝ) < 1/50)
  refine hi.lift ?_
  have he : ∀ᵐ ω ∂P, ∀ i < J, 1-D₁ i (epoch J (i+1)) ω ≤
      1-B₀ i+errorRow P ℱ D₁ J i ω+δ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => ?_
    have h₁ := hw i h
    have h₂ := (div_le_one h₁.hh).mpr h₁.hT.2
    filter_upwards [h₁.correction h le_rfl] with ω hω
    unfold errorRow
    linarith only [(abs_le.mp hω).1,(mul_le_of_le_one_right h₁.err.1 h₂).trans hk]
  filter_upwards [he] with ω hω h₀ k hn
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i h =>
    hω i ((Finset.mem_range.mp h).trans_le hn))).trans ?_
  have hp := h₀.one (cushion_nn hd) hn
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold partialSum at hp
  unfold cushion at *
  linarith only [hb k hn,hp]

def bg (Y : Path Ω) (a L S h ξ : ℝ) (ω : Ω) :=
  observe (Y S ω) (screenTest a L h ξ)
def geo (X Y : Path Ω) (δ S h ξ : ℝ) (ω : Ω) :=
  difference (X S ω) (Y S ω) (broad δ h ξ)/capital X Y S ω
def toll (X Y : Path Ω) (a L δ S h ξ : ℝ) (ω : Ω) :=
  (1-bg Y a L S h ξ ω)+(1-geo X Y δ S h ξ ω)
def charges (X Y : Path Ω) (a L δ ξ : ℝ) (J i : ℕ) :=
  toll X Y a L δ (epoch J (i+1)) (grid (i+1)) ξ

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
include q₀

lemma budget_bg (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ)
    (hb : ∀ k ≤ J, Mix.ledger a L ξ k η ≤ δ*k+C) :
    Likely Q₀ (1/50) (fun ω => ∀ k ≤ J, ∑ i ∈ Finset.range k,
      (1-bg Y a L (epoch J (i+1)) (grid (i+1)) ξ ω) ≤ 3*δ*k+C+cushion δ) := by
  let _ := q₀.prob
  have hw i (hi : i < J) :=
    q₀.watch_screen hL ⟨epoch_nn hi,epoch_le J (i+1)⟩ (grid_pos _) (grid_le _)
      ⟨hd.1.le,hd.2⟩ hl ξ
  have hm := watch_sum hd.1 le_rfl hw (C := C) (fun k hk => by
    apply le_trans _ (hb k hk)
    exact Finset.sum_le_sum fun i h => start_bill hL i
      ⟨epoch_nn ((Finset.mem_range.mp h).trans_le hk),epoch_le _ _⟩ _ _ _)
  simpa only [bg,sensor,sub_self,P_zero] using hm

lemma budget_geo (hd : δ ∈ Ioc (0:ℝ) 1) (hp : Pin μ η m₀ ξ) (J : ℕ) :
    Likely Q₀ (1/50) (fun ω => ∀ k ≤ J, ∑ i ∈ Finset.range k,
      (1-geo X Y δ (epoch J (i+1)) (grid (i+1)) ξ ω) ≤ 3*δ*k+cushion δ) := by
  let _ := q₀.prob
  have hw i (hi : i < J) :=
    q₀.watch_location hp ⟨epoch_nn hi,epoch_le J (i+1)⟩ (grid_pos _) (grid_le _) hd
  have hm := watch_sum hd.1 hd.1.le hw (C := 0) (fun k hk => by
    refine (Finset.sum_le_sum (s := Finset.range k) (fun i h => broad_start hd.1 (grid_pos (i+1))
      ⟨epoch_nn ((Finset.mem_range.mp h).trans_le hk),epoch_le _ _⟩ ξ)).trans ?_
    simp [mul_comm])
  simpa only [geo,centerMass,sub_self,P_zero,add_zero] using hm

lemma budget_charges (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ)
    (hp : Pin μ η m₀ ξ) (hb : ∀ k ≤ J, Mix.ledger a L ξ k η ≤ δ*k+C) :
    Likely Q₀ (2/50) (fun ω => ∀ k ≤ J,
      partialSum (charges X Y a L δ ξ J) k ω ≤ 6*δ*k+C+2*cushion δ) := by
  let _ := q₀.prob
  have hi := (q₀.budget_bg hd hL hl hb).and (q₀.budget_geo hd hp J)
  refine (hi.weaken (by norm_num : (1:ℝ)/50+1/50 ≤ 2/50)).mono ?_
  intro ω hω k hk
  unfold partialSum charges toll
  rw [Finset.sum_add_distrib]
  linarith only [hω.1 k hk,hω.2 k hk]

end Share
end StableHeat.Growth
