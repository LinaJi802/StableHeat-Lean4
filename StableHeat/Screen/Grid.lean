import StableHeat.Screen.Variance

/-! The dyadic grid and its simultaneous prefix estimate. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def grid (j : ℕ) := (1/2:ℝ)^j
lemma grid_pos (j) : 0 < grid j := by unfold grid; positivity
lemma grid_le (j) : grid j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma grid_mem (j) : grid j ∈ Ioc (0:ℝ) 1 := ⟨grid_pos j,grid_le j⟩
lemma grid_anti : Antitone grid := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma grid_succ (n) : grid (n+1) = grid n / 2 := by rw [grid,grid,pow_succ]; ring
@[simp] lemma grid_zero : grid 0 = 1 := by simp [grid]
lemma grid_lim : Tendsto grid atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma grid_ratio (d : ℝ) {i j : ℕ} (hij : i ≤ j) :
    (grid (j+1)/grid (i+1))^d = ((1/2:ℝ)^d)^(j-i) := by
  unfold grid
  rw [div_eq_mul_inv,← pow_sub₀ (1/2:ℝ) (by norm_num) (by omega : i+1 ≤ j+1),show j+1-(i+1) = j-i by omega,
    ← rpow_natCast_mul (by norm_num),mul_comm, rpow_mul_natCast (by norm_num)]

def bill (a L x : ℝ) (j : ℕ) (μ : State) :=
  1 - Z μ x (test a (grid (j+1)) (fun y => L*exp (-(1/64)*y^2)))
def ledger (a L x : ℝ) (n : ℕ) (μ : State) := ∑ j ∈ Finset.range n, bill a L x j μ
def varGrid (a L x t : ℝ) (X : Path Ω) (j : ℕ) :=
  variableZ X t x (test a (grid (j+1)) (fun y => L*exp (-(1/64)*y^2)))

lemma grid_local (a : ℝ) (hL : 0 ≤ L) (hle : L ≤ C) (n : ℕ) :
    Local a 64 C (grid n) (test a (grid n) (fun y => L*exp (-(1/64)*y^2))) :=
  local_test (show (0:ℝ) < 1/64 by norm_num) (by norm_num) (by norm_num)
    (by fun_prop) (hL.trans hle) (fun x => ⟨by positivity,
      mul_le_mul_of_nonneg_right hle (exp_pos _).le⟩) (grid_pos n)

lemma grid_ct (a L : ℝ) (n : ℕ) :
    Continuous (test a (grid n) (fun y => L*exp (-(1/64)*y^2))) := by unfold test; fun_prop

def ratio (a : ℝ) := (1/2:ℝ)^omega a
lemma ratio_mem (ha : a ∈ Ioo (1:ℝ) 2) : ratio a ∈ Ioo (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos (by norm_num) _,rpow_lt_one (by norm_num) (by norm_num) (omega_bounds ha).1⟩

variable {J : ℕ}

lemma Constants.weak (K : Constants a μ 64) (H : Spot N μ X u (grid J) t x)
    (hL : L ∈ Ioc (0:ℝ) 1) :
    Weak (biased P a (grid J) u t x) (varGrid a L x t X) J K.mixing (ratio a) := by
  have h j := grid_local a hL.1.le hL.2 (j+1)
  refine ⟨fun j => regular_Z H.S H.hd.1.le (h j).hg _,
    fun j ω => ⟨(Z_bd _ _ (h j).hg).1.le,(Z_bd _ _ (h j).hg).2⟩,K.mixing_pos,ratio_mem K.ha,?_⟩
  intro i j hij hj
  have he := K.mix_bd H (grid_anti hj) (grid_anti (Nat.add_le_add_right hij 1))
    (grid_le (i+1)) (h j) (h i) (grid_ct ..) (grid_ct ..)
  rw [grid_ratio _ hij] at he
  exact (le_abs_self _).trans he

def allowance (C r η : ℝ) := prefixAllowance (deviation C r) (η/2) (1/8)
lemma allowance_pos (C r : ℝ) (hη : 0 < b) : 0 < allowance C r b := by
  unfold allowance prefixAllowance; positivity

lemma Weak.simultaneous {η : ℝ} {F : ℕ → Ω → ℝ} (H : Weak P F J C r)
    (hη : 0 < η) (he : ∀ j < J, (∫ ω, 1-F j ω ∂P) ≤ η/2) :
    1-1/8 ≤ P.real {ω | ∀ n ≤ J,
      ∑ j ∈ Finset.range n, (1-F j ω) ≤ η*n+allowance C r η} := by
  have hu : 1 ≤ deviation C r ^ 2 := by
    have hc := H.const
    have hr := sub_pos.mpr H.range.2
    rw [deviation,sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have h := prefix_bound P (centered P F) J (deviation C r) (η/2) (1/8) (by positivity)
    (by norm_num) (fun j _ => ⟨(H.square j).1,(H.square j).2.trans hu⟩) H.variance
  apply h.trans
  refine measureReal_mono ?_
  intro ω hω n hn
  have hb : partialSum (centered P F) n ω ≤ η/2*n + allowance C r η := by
    rcases n.eq_zero_or_pos with e|e
    · subst n
      simpa [partialSum] using (allowance_pos C r hη).le
    · have hh := (le_abs_self _).trans (hω n hn 0 e)
      simpa [partialSum,allowance] using hh
  have hc (j) (hj : j ∈ Finset.range n) : 1 - F j ω ≤ centered P F j ω + η/2 := by
    have hh := he j ((Finset.mem_range.mp hj).trans_le hn)
    rw [integral_sub (integrable_const _) (H.int j),integral_const,probReal_univ,one_smul] at hh
    unfold centered; linarith
  apply (Finset.sum_le_sum hc).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold partialSum at hb
  linarith

lemma Constants.prefix {η : ℝ} (K : Constants a μ 64) (H : Spot N μ X u (grid J) t x)
    (hL : L ∈ Ioc (0:ℝ) 1) (hη : 0 < η) (he : K.enter*L^(a-1) ≤ η/2) :
    1-1/8 ≤ (biased P a (grid J) u t x).real {ω | ∀ n ≤ J,
      ledger a L x n (X t ω) ≤ η*n + allowance K.mixing (ratio a) η} := by
  have hp := H.prob
  exact (K.weak H hL).simultaneous hη (fun j hj =>
    (K.enter_bd H (grid_anti hj) (grid_le (j+1)) hL.2
      (grid_local a hL.1.le le_rfl _) (grid_ct ..)).trans he)

end StableHeat.Mix
