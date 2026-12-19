import StableHeat.Two.Sum

/-! The diagonal and the ordered off-diagonal give a uniform second moment. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u v : Cut.States} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


open Cut (Target States net Ordered evolve walk)
variable {D₀ : Target} {ϖ : World}

lemma Roster.square (h : Roster a d μ B K U ω S) (D₀ : Target) :
    victories a d μ B K D₀ U ω ^ 2 = victories a d μ B K D₀ U ω +
      (sumPairs (U.duet a d μ B K D₀) ω + sumPairs (U.duet a d μ B K D₀) ω) := by
  classical
  let F := fun p => flag (U.hit a d μ B K D₀ ω p)
  let J := U.duet a d μ B K D₀ ω
  have hv : victories a d μ B K D₀ U ω = ∑ p ∈ S, F p := by
    refine h.total ?_
    intro p hp
    by_contra hn
    exact hp (no (fun he => hn he.1))
  have hj : sumPairs (U.duet a d μ B K D₀) ω = ∑ p ∈ S, ∑ q ∈ S, J p q := by
    refine h.pair_sum fun p q he => ?_
    obtain ⟨_,hp,hq⟩ := U.duet_requires he
    exact ⟨hp.1,hq.1⟩
  have he (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      F p * F q = (if p = q then F q else 0) + (J p q + J q p) := by
    rcases lt_trichotomy p.1 q.1 with h₁|h₁|h₁
    · have hn : p ≠ q := fun eq => h₁.ne (congrArg Prod.fst eq)
      simp [F,J,Rule.duet,hn,h₁,not_lt.mpr h₁.le,flag_and,show flag False = 0 from no id]
    · obtain rfl := h.time hp hq h₁
      by_cases hm : U.hit a d μ B K D₀ ω p <;> simp [F,J,Rule.duet,hm,flag]
    · have hn : p ≠ q := fun eq => h₁.ne (congrArg Prod.fst eq.symm)
      simp [F,J,Rule.duet,hn,h₁,not_lt.mpr h₁.le,flag_and,show flag False = 0 from no id,mul_comm]
  rw [hv,hj,sq,Finset.sum_mul_sum]
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ((if p = q then F q else 0) + (J p q + J q p)) :=
      Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl (he p hp)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ite_eq_left hp)
        (congrArg (_ + ·) Finset.sum_comm)

def second (a B K : ℝ) (D₀ : Target) (H : Bounds) :=
  (D₀.cost + (off a B K D₀ H + off a B K D₀ H)) * (major a H * (K+1))
lemma second_pos (a B) (hK : 0 < K) (D₀ H) : 0 < second a B K D₀ H :=
  mul_pos (add_pos_of_pos_of_nonneg D₀.cost_pos (add_nonneg (off_nn _ _ hK.le ..)
    (off_nn _ _ hK.le ..))) (mul_pos (major_pos ..) (add_pos hK one_pos))

lemma Ready.second_moment (hr : Ready a d μ B K c D₀ U) :
    (∫⁻ ω, victories a d μ B K D₀ U ω ^ 2 ∂base a) ≤ ENNReal.ofReal (second a B K D₀ U.H) := by
  have hi : ∀ᵐ ω ∂base a, victories a d μ B K D₀ U ω ^ 2 =
      victories a d μ B K D₀ U ω + (sumPairs (U.duet a d μ B K D₀) ω +
        sumPairs (U.duet a d μ B K D₀) ω) :=
    hr.toSelected.lists.mono fun ω hw => by obtain ⟨S,hS⟩ := hw; exact hS.square D₀
  have ho := off_nn a B hr.hK.le D₀ U.H
  rw [lintegral_congr_ae hi,lintegral_add_left (mvictories ..),
    lintegral_add_left (msumPairs (U.mduet ..))]
  refine (add_le_add (hr.toSelected.first_upper D₀) (add_le_add hr.sum_off hr.sum_off)).trans ?_
  rw [← add_mul,← add_mul,second,ENNReal.ofReal_mul (add_nonneg D₀.cost_pos.le (add_nonneg ho ho)),
    ENNReal.ofReal_add D₀.cost_pos.le (add_nonneg ho ho),ENNReal.ofReal_add ho ho]
  exact mul_le_mul_right hr.toSelected.upper _

end StableHeat.Selection
