import StableHeat.Stay.Scales

/-! A deterministic clock dominating increments, and a Lipschitz bound away from a finite set. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}


/-- On the compact interval, total variation is bounded by R. Away from W the path is Lipschitz. -/
def Paced (T R : ℝ) (Y : ℝ → ℝ) (W : Finset ℝ) : Prop :=
  ∃ C ≥ 0, ∃ A : ℝ → ℝ, A T - A 0 ≤ R ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    |Y t-Y s| ≤ A t-A s ∧ ((∀ r ∈ W, r ∉ Ioc s t) → |Y t-Y s| ≤ C*(t-s))

lemma Paced.sub (hy : Paced T R Y W₁) (hz : Paced T D Z W₂) :
    Paced T (R+D) (fun t => Y t-Z t) (W₁ ∪ W₂) := by
  obtain ⟨C,hC,A,hA,hi⟩ := hy
  obtain ⟨L,hL,E,hE,hj⟩ := hz
  refine ⟨C+L,add_nonneg hC hL,fun t => A t+E t,by linarith,?_⟩
  intro s t hs ht hT
  rw [sub_sub_sub_comm]
  obtain ⟨hi,hi'⟩ := hi s t hs ht hT
  obtain ⟨hj,hj'⟩ := hj s t hs ht hT
  refine ⟨(abs_sub ..).trans (by linarith only [hi,hj]),fun he => (abs_sub ..).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hi' (fun r hr => he r (Finset.mem_union_left _ hr)))
    (hj' (fun r hr => he r (Finset.mem_union_right _ hr)))

def cap (K x : ℝ) := min K (max 0 x)
lemma cap_le (K x) : cap K x ≤ K := min_le_left .. 
lemma cap_nn (hK : 0 ≤ K) (x) : 0 ≤ cap K x := le_min hK (le_max_left ..)
lemma cap_mem (h : x ∈ Icc 0 K) : cap K x = x := by rw [cap,max_eq_right h.1,min_eq_right h.2]
lemma cap_mono (hx : 0 ≤ x) (K) : cap K x ≤ x := by rw [cap,max_eq_right hx]; exact min_le_right ..
lemma cap_lip (K x y) : |cap K x - cap K y| ≤ |x-y| := by
  rw [cap,cap,min_comm K,min_comm K,max_comm (0:ℝ),max_comm (0:ℝ)]
  exact (abs_min_sub_min_le_max ..).trans (max_le (abs_max_sub_max_le_abs ..) (by simp))
lemma cap_bound (hK : 0 ≤ K) (x y) : |cap K x - cap K y| ≤ K :=
  abs_le.mpr ⟨by linarith [cap_nn hK x,cap_le K y],by linarith [cap_nn hK y,cap_le K x]⟩
lemma Paced.cap (hy : Paced T R Y W₁) (K) : Paced T R (fun r => Cut.cap K (Y r)) W₁ := by
  obtain ⟨C,hC,A,hA,hi⟩ := hy
  refine ⟨C,hC,A,hA,fun s t hs ht hT => ?_⟩
  have h := hi s t hs ht hT
  exact ⟨(cap_lip ..).trans h.1,fun e => (cap_lip ..).trans (h.2 e)⟩

def stride (T : ℝ) (n : ℕ) := T / ((n:ℝ)+1)
def tick (T : ℝ) (n l : ℕ) := (l:ℝ)*stride T n
lemma stride_nn (ht : 0 ≤ T) (n) : 0 ≤ stride T n := by unfold stride; positivity
lemma stride_lim (T) : Tendsto (stride T) atTop (𝓝 0) := by
  simpa [stride,mesh,div_eq_mul_inv] using!
    (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_mul T
@[simp] lemma tick_zero (T n) : tick T n 0 = 0 := by simp [tick]
@[simp] lemma tick_end (T n) : tick T n (n+1) = T := by
  rw [tick,stride,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
lemma tick_succ (T n l) : tick T n (l+1) = tick T n l + stride T n := by simp [tick,add_mul]
lemma tick_mono (ht : 0 ≤ T) (n) : Monotone (tick T n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (stride_nn ht n)
lemma tick_mem (ht : 0 ≤ T) (hl : l ≤ n+1) : tick T n l ∈ Icc 0 T :=
  ⟨(tick_zero T n).symm.trans_le (tick_mono ht n (Nat.zero_le _)),
    (tick_mono ht n hl).trans_eq (tick_end T n)⟩

lemma partition_bound (ht : 0 ≤ T) {A : ℝ → ℝ} (hA : A T - A 0 ≤ R)
    (hi : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → |Y t-Y s| ≤ A t-A s) (n) :
    ∑ l ∈ Finset.range (n+1), |Y (tick T n (l+1))-Y (tick T n l)| ≤ R := by
  refine le_trans (Finset.sum_le_sum (g := fun l => A (tick T n (l+1))-A (tick T n l)) ?_) ?_
  · intro l hl
    have he := Finset.mem_range.mp hl
    exact hi _ _ (tick_mem ht he.le).1 (tick_mono ht _ (Nat.le_succ _)) (tick_mem ht he).2
  simpa using (Finset.sum_range_sub (fun l => A (tick T n l)) (n+1)).trans_le
    (by simp [hA])

end StableHeat.Cut

