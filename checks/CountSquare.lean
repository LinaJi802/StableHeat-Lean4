import checks.PackingSum

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

lemma expand_square (h : Candidates a U.j ω S) (d μ B K H c) :
    countS U a d μ B K H (ω,c) ^ 2 = countS U a d μ B K H (ω,c) +
      (sumPairs (bothHit U a d μ B K H c) ω + sumPairs (bothHit U a d μ B K H c) ω) := by
  classical
  let R := selected U a d μ B K ω c S
  let F := fun p => flag (hit U a d μ B K H c ω p)
  let J := bothHit U a d μ B K H c ω
  have hv : countS U a d μ B K H (ω,c) = ∑ p ∈ R, F p := by
    refine sum_selected h ?_
    intro p hp
    by_contra hn
    exact hp (no (fun he => hn he.1))
  have hj : sumPairs (bothHit U a d μ B K H c) ω = ∑ p ∈ R, ∑ q ∈ R, J p q := by
    refine sum_selected_pairs h fun p q he => ?_
    by_contra hn
    exact he (no (fun hh => hn ⟨hh.2.1.1,hh.2.2.1⟩))
  have he (p) (hp : p ∈ R) (q) (hq : q ∈ R) :
      F p * F q = (if p = q then F q else 0) + (J p q + J q p) := by
    rcases lt_trichotomy p.1 q.1 with h₁|h₁|h₁
    · have hn : p ≠ q := fun eq => h₁.ne (congrArg Prod.fst eq)
      simp [F,J,bothHit,hn,h₁,not_lt.mpr h₁.le,flag_and,show flag False = 0 from no id]
    · obtain rfl := h.time (mem_selected.mp hp).1 (mem_selected.mp hq).1 h₁
      by_cases hm : hit U a d μ B K H c ω p <;> simp [F,J,bothHit,hm,flag]
    · have hn : p ≠ q := fun eq => h₁.ne (congrArg Prod.fst eq.symm)
      simp [F,J,bothHit,hn,h₁,not_lt.mpr h₁.le,flag_and,show flag False = 0 from no id,mul_comm]
  rw [hv,hj,sq,Finset.sum_mul_sum]
  calc
    _ = ∑ p ∈ R, ∑ q ∈ R, ((if p = q then F q else 0) + (J p q + J q p)) :=
      Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl (he p hp)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ite_eq_left hp)
        (congrArg (_ + ·) Finset.sum_comm)


def crossRate (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  off a B K H (relax D) + off a B K H (relax D)

lemma crossRate_nn (a B) (hK : 0 ≤ K) (H D) : 0 ≤ crossRate a B K H D :=
  add_nonneg (off_nn _ _ hK ..) (off_nn _ _ hK ..)

lemma given_coins (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    (∫⁻ ω, countS U a d μ B K H (ω,c) ^ 2 ∂base a) ≤
      (∫⁻ ω, countS U a d μ B K H (ω,c) ∂base a) +
      ENNReal.ofReal (crossRate a B K H U.H) * ∫⁻ ω, terminalSum U a d μ B K (ω,c) ∂base a := by
  have he : ∀ᵐ ω ∂base a, countS U a d μ B K H (ω,c)^2 = countS U a d μ B K H (ω,c) +
      (sumPairs (bothHit U a d μ B K H c) ω + sumPairs (bothHit U a d μ B K H c) ω) :=
    (candidates hs.ha U.j).mono fun ω hw => by obtain ⟨S,h⟩ := hw; exact expand_square h .. 
  have hm : Measurable fun ω => countS U a d μ B K H (ω,c) :=
    (mcountS _ _ _ _ _ _ hs.hj).comp (measurable_id'.prodMk measurable_const)
  have ho := off_nn a B hs.hK.le H (relax U.H)
  have hi := off_diagonal hs hc
  rw [lintegral_congr_ae he,lintegral_add_left hm,
    lintegral_add_left (msumPairs (mbothHit _ _ _ _ _ _ _ hs.hj)),
    crossRate,ENNReal.ofReal_add ho ho,add_mul]
  exact add_le_add le_rfl (add_le_add hi hi)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.expand_square
#print axioms StableHeat.Cut.Concentration.given_coins

