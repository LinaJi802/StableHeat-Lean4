import StableHeat.Jet.Algebra

/-! Convergence of a perturbed scalar contraction. -/
noncomputable section
namespace StableHeat.Jet
open Real Filter Topology
variable {q : ℝ}

lemma contract {x e : ℕ → ℝ} (hq : q ∈ Set.Ico (0:ℝ) 1)
    (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, |x (n+1)| ≤ q * |x n| + e n) : Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have h₀ := hq.1
  have h₁ := hq.2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually_le_const
    (show 0 < (1-q)*(ε/2) by positivity))
  have hb (n : ℕ) : |x (N+n)| ≤ q^n * |x N| + ε/2 := by
    induction n with
    | zero => simp only [Nat.add_zero,pow_zero,one_mul]; linarith
    | succ n ih =>
      refine (hs (N+n)).trans ((add_le_add (mul_le_mul_of_nonneg_left ih h₀)
        (hN _ (Nat.le_add_right _ _))).trans_eq ?_)
      rw [pow_succ]; ring
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const |x N|
  rw [zero_mul] at hl
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hl.eventually_lt_const (half_pos hε))
  refine ⟨N+K,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right N K).trans hn)
  have hm := hK k (by omega)
  linarith only [hb k,hm]

variable {ι : Type*} {A B F : Test ι} {c M : ℝ}

def step (A B : Test ι) (c : ℝ) (G : Test ι) := A + B*G + c • (G*G)
def iter (A B : Test ι) (c : ℝ) : ℕ → Test ι
  | 0 => Test.const 0
  | n+1 => step A B c (iter A B c n)

lemma step_val (A B : Test ι) (c : ℝ) (G : Test ι) (x) :
    (step A B c G).val x = A.val x + B.val x * G.val x + c * G.val x^2 := by
  simp only [step,Test.add_val,Test.smul_val,Test.mul_val,sq]

lemma step_dir (A B : Test ι) (c : ℝ) (G : Test ι) (x j) :
    (step A B c G).dir x j =
      (B.val x + 2*c*G.val x)*G.dir x j + (A.dir x j + B.dir x j * G.val x) := by
  simp only [step,Test.add_dir,Test.smul_dir,Test.mul_dir]; ring

lemma step_diff (A B : Test ι) (c : ℝ) (G : Test ι) (x j) :
    (step A B c G).diff x j =
      (B.val x + c*(G.val x+G.val (x+j)))*G.diff x j +
        (A.diff x j + B.diff x j * G.val (x+j)) := by
  simp only [Test.diff,step_val]; ring

lemma step_rem (A B : Test ι) (c : ℝ) (G : Test ι) (x j) :
    (step A B c G).rem x j =
      (B.val x + 2*c*G.val x)*G.rem x j + (A.rem x j + B.rem x j * G.val x) +
        (B.diff x j * G.diff x j + c * (G.diff x j * G.diff x j)) := by
  simp only [step,Test.rem_add,Test.rem_mul,Test.rem_smul]; ring

/-- A nonnegative attracting solution of a quadratic equation. -/
structure Attractor (A B : Test ι) (c M q : ℝ) (F : Test ι) : Prop where
  a : ∀ x, 0 ≤ x → 0 ≤ A.val x
  b : ∀ x, 0 ≤ x → 0 ≤ B.val x
  cpos : 0 ≤ c
  mpos : 0 ≤ M
  ratio : q ∈ Set.Ico (0:ℝ) 1
  value : ∀ x, 0 ≤ x → F.val x ∈ Set.Icc 0 M
  strict : ∀ x, 0 ≤ x → B.val x + 2*c*M ≤ q
  fixed : ∀ x, 0 ≤ x → F.val x = (step A B c F).val x
  deriv : ∀ x, 0 ≤ x → ∀ j, F.dir x j = (step A B c F).dir x j

namespace Attractor
variable (h : Attractor A B c M q F) {x : Vec ι}

include h

lemma range (n) (hx : 0 ≤ x) : (iter A B c n).val x ∈ Set.Icc 0 (F.val x) := by
  induction n with
  | zero => exact ⟨le_rfl,(h.value _ hx).1⟩
  | succ n ih =>
    rw [iter,step_val]
    constructor
    · exact add_nonneg (add_nonneg (h.a _ hx) (mul_nonneg (h.b _ hx) ih.1))
        (mul_nonneg h.cpos (sq_nonneg _))
    · rw [h.fixed _ hx,step_val]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.2 (h.b _ hx)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ih.1 ih.2 _) h.cpos)

lemma interval (n) (hx : 0 ≤ x) : (iter A B c n).val x ∈ Set.Icc 0 M :=
  ⟨(h.range n hx).1,(h.range n hx).2.trans (h.value _ hx).2⟩

lemma coeff (hx : 0 ≤ x) {u v : ℝ} (hu : u ∈ Set.Icc 0 M) (hv : v ∈ Set.Icc 0 M) :
    |B.val x+c*(u+v)| ≤ q := by
  rw [abs_of_nonneg (add_nonneg (h.b _ hx) (mul_nonneg h.cpos (add_nonneg hu.1 hv.1)))]
  refine le_trans (add_le_add le_rfl ?_) (h.strict _ hx)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) h.cpos]

lemma coeff₂ (n) (hx : 0 ≤ x) : |B.val x + 2*c*(iter A B c n).val x| ≤ q := by
  rw [show 2*c*(iter A B c n).val x = c*((iter A B c n).val x + (iter A B c n).val x) by ring]
  exact h.coeff hx (h.interval _ hx) (h.interval _ hx)

lemma tends (hx : 0 ≤ x) : Tendsto (fun n => (iter A B c n).val x) atTop (𝓝 (F.val x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have hh : Tendsto (fun n => (iter A B c n).val x - F.val x) atTop (𝓝 0) := by
    apply contract (e := fun _ => 0) h.ratio tendsto_const_nhds
    intro n
    have he := h.fixed _ hx
    rw [step_val] at he
    have eq : (iter A B c (n+1)).val x - F.val x =
        (B.val x+c*((iter A B c n).val x+F.val x))*((iter A B c n).val x-F.val x) := by
      rw [iter,step_val]; linarith only [he]
    rw [eq,abs_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (h.coeff hx (h.interval _ hx) (h.value _ hx))
      (abs_nonneg _)
  simpa using hh.abs

lemma converges : Test.Converges (iter A B c) F := by
  refine ⟨fun _ hx => h.tends hx,fun x hx j => ?_⟩
  let k := B.dir x j + 2*c*F.dir x j
  have he : Tendsto (fun n => |((iter A B c n).val x - F.val x)*k|) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul,abs_zero] using (((h.tends hx).sub_const (F.val x)).mul_const k).abs
  have hh : Tendsto (fun n => (iter A B c n).dir x j - F.dir x j) atTop (𝓝 0) := by
    apply contract h.ratio he
    intro n
    have hd := h.deriv _ hx j
    rw [step_dir] at hd
    have eq : (iter A B c (n+1)).dir x j - F.dir x j =
        (B.val x+2*c*(iter A B c n).val x)*((iter A B c n).dir x j-F.dir x j) +
          ((iter A B c n).val x-F.val x)*k := by
      rw [iter,step_dir]; unfold k; linarith only [hd]
    rw [eq]
    exact abs_sum (abs_product (h.coeff₂ _ hx) le_rfl) le_rfl
  simpa using hh.add_const (F.dir x j)

end Attractor
end StableHeat.Jet
