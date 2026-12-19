import StableHeat.Success.Right

/-! One-point success probability by returning from the tilted law. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}

variable {X Y₀ : ℝ → States}
variable {H : Target}

namespace Target
def offer (H : Target) := 1/(2*H.K)
def cost (H : Target) := 1/H.floor
lemma offer_pos (H : Target) : 0 < H.offer := div_pos one_pos (mul_pos two_pos H.hk)
lemma cost_pos (H : Target) : 0 < H.cost := div_pos one_pos H.floor_pos

lemma tilted (J : Couple a d u.1 u.2 m) (hp : Pin u.1 u.2 m x)
    (ht : T ∈ Icc (0:ℝ) (1-grid j))
    (hl : Likely (biased a d u.1 u.2 m) (1/5) (LowerPath (excess a d u.1 u.2) j H.β H.z))
    (hc : Likely (biased a d u.1 u.2 m) (1/5) (Checks (ceilingTest a d u.1 u.2 H.K) T)) :
    Likely (biased a d u.1 u.2 m) (1/2) (fun ω => ω ∈ H.success a d x T u) := by
  have := J.prob
  have he := (hl.and hc).and (H.time.focus H.hl J hp)
  refine (he.mono ?_).weaken (by norm_num)
  rintro ω ⟨⟨h₁,h₂⟩,h₃⟩
  constructor
  · intro q
    have hr := check_mem ht.1 q
    have hn := rpow_le_rpow hr.1 (le_add_of_nonneg_left (grid_pos j).le) H.hβ.le
    exact ⟨(mul_le_mul_of_nonneg_left hn H.hz.le).trans
      (h₁ _ (Icc_subset_Icc_right ht.2 hr)),sub_nonneg.mp (h₂ q)⟩
  exact fun i q => sub_nonneg.mp (h₃ i q)

lemma lower (J : Couple a d u.1 u.2 m) (ht : T ∈ Icc (1/2 : ℝ) 1)
    (hl : Likely (biased a d u.1 u.2 m) (1/2) (fun ω => ω ∈ H.success a d x T u)) :
    ENNReal.ofReal H.offer * ENNReal.ofReal m ≤ base a (H.success a d x T u) := by
  have := J.prob
  have hs := H.read a d x u ht.1
  have hp := hl.lower
  have h₀ : 0 ≤ T := by linarith only [ht.1]
  rw [ofPred_mem_eq,J.event ⟨h₀,ht.2⟩ hs,le_div_iff₀ J.pos] at hp
  have hq := hp.trans (setIntegral_mono_on (J.int h₀).integrableOn (integrable_const H.K)
    ((flow a).le _ _ hs) (fun ω hw => (record.last hw ht.1).2))
  rw [setIntegral_const,smul_eq_mul] at hq
  rw [← ENNReal.ofReal_mul H.offer_pos.le,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  unfold offer
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos two_pos H.hk)]
  change 1*m ≤ (base a).real _ * (2*H.K)
  linarith only [hq]

lemma upper (H : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (ht : 1/2 ≤ T) (x) :
    base a (H.success a d x T u) ≤ ENNReal.ofReal H.cost * ENNReal.ofReal (net u) := by
  have hi := terminal_net (E := H.success a d x T u) ha hd hu (by linarith only [ht] : 0 ≤ T)
    H.floor_pos.le (fun _ hw => (record.last hw ht).1)
  rw [← ENNReal.ofReal_mul H.cost_pos.le,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_nonneg H.cost_pos.le hu.nn)]
  rw [cost,div_mul_eq_mul_div,one_mul,le_div_iff₀ H.floor_pos]
  exact hi
end Target
end StableHeat.Cut
