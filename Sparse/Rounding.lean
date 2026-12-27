import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sparse
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def A (i j : V) : ℝ := if G.Adj i j then 1 else 0
def B (x y : V → ℝ) : ℝ := ∑ i, ∑ j, A G i j * x i * y j
def dotAt (x : V → ℝ) (i : V) : ℝ := ∑ j, A G i j * x j
def ind (s : Set V) (i : V) : ℝ := if i ∈ s then 1 else 0

omit [Fintype V] in
lemma symA (i j : V) : A G i j = A G j i := by
  simp [A, G.adj_comm]
lemma symB (x y : V → ℝ) : B G x y = B G y x := by
  unfold B
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [symA G j i]
  ring

lemma B_ind (x : V → ℝ) (s : Set V) :
    B G (ind s) x = ∑ i : s, dotAt G x i := by
  rw [← sum_subtype (univ.filter (· ∈ s)) (by simp : ∀ i, i ∈ univ.filter (· ∈ s) ↔ i ∈ s),
    sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [h, ind, dotAt]

lemma count (s : Set V) : B G (ind s) (ind s) = 2 * ((G.induce s).edgeSet.ncard : ℝ) := by
  let H := G.induce s
  rw [B_ind]
  have e : ∀ i : s, dotAt G (ind s) i = (H.degree i : ℝ) := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_boole]
    have eq : ∀ j : s, (if H.Adj i j then (1:ℝ) else 0) = A G i j := by
      intro j
      simp [H, A]
    simp_rw [eq]
    rw [← sum_subtype (univ.filter (· ∈ s)) (by simp : ∀ j, j ∈ univ.filter (· ∈ s) ↔ j ∈ s) (A G i),
      sum_filter]
    simp [dotAt, ind]
  simp_rw [e]
  rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges]
  simp [H, edgeFinset, Set.ncard_eq_toFinset_card']

lemma mass (s : Set V) : ∑ i, ind s i = (s.ncard : ℝ) := by
  simp [ind, Set.ncard_eq_toFinset_card']

def move (x : V → ℝ) (i j : V) (t : ℝ) (v : V) :=
  x v + (if i = v then t else 0) - (if j = v then t else 0)

lemma shift (x y : V → ℝ) (i j : V) (t : ℝ) :
    B G (move x i j t) y = B G x y + t * dotAt G y i - t * dotAt G y j := by
  have key (u : V → ℝ) : B G u y = ∑ v, u v * dotAt G y v := by
    simp only [B, dotAt, mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro k _
    ring
  simp [key, move, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul]

lemma move_cost (x : V → ℝ) (i j : V) (t : ℝ) (ht : 0 ≤ t)
    (h : dotAt G x i ≤ dotAt G x j) :
    B G (move x i j t) (move x i j t) ≤ B G x x := by
  have d (k : V) : dotAt G (move x i j t) k =
      dotAt G x k + A G k i * t - A G k j * t := by
    simp [dotAt, move, mul_sub, mul_add, mul_ite, sum_sub_distrib, sum_add_distrib]
  have ha (u v : V) : 0 ≤ A G u v := by unfold A; split <;> norm_num
  have loop (v : V) : A G v v = 0 := by simp [A]
  rw [shift, symB, shift, d, d, loop, loop]
  linarith only [mul_le_mul_of_nonneg_left h ht, mul_nonneg (ha i j) (sq_nonneg t),
    mul_nonneg (ha j i) (sq_nonneg t)]

def inside (x : V → ℝ) := univ.filter fun i => 0 < x i ∧ x i < 1

lemma step (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (i j : V) (hi : i ∈ inside x) (hj : j ∈ inside x) (hne : i ≠ j)
    (hd : dotAt G x i ≤ dotAt G x j) :
    ∃ y : V → ℝ, (∀ v, y v ∈ Set.Icc (0:ℝ) 1) ∧ (∑ v, y v) = ∑ v, x v ∧
      B G y y ≤ B G x x ∧ (inside y).card < (inside x).card := by
  simp only [inside, mem_filter, mem_univ, true_and] at hi hj
  let t := min (1-x i) (x j)
  have ht : 0 ≤ t := le_min (by linarith [hi.2]) hj.1.le
  have hi' : t ≤ 1 - x i := min_le_left _ _
  have hj' : t ≤ x j := min_le_right _ _
  refine ⟨move x i j t, ?_, ?_, move_cost G x i j t ht hd, card_lt_card ?_⟩
  · intro v
    by_cases h : i = v
    · subst v
      simp [move, Ne.symm hne, Set.mem_Icc]
      constructor <;> linarith [hi.1]
    by_cases h' : j = v
    · subst v
      simp [move, hne, Set.mem_Icc]
      constructor <;> linarith [hj.2]
    simpa [move, h, h'] using hx v
  · simp [move, sum_sub_distrib, sum_add_distrib]
  · refine ⟨?_, ?_⟩
    · intro v hv
      by_cases h : i = v
      · subst v; exact mem_filter.mpr ⟨mem_univ _, hi⟩
      by_cases h' : j = v
      · subst v; exact mem_filter.mpr ⟨mem_univ _, hj⟩
      simpa [inside, move, h, h'] using hv
    · intro h
      rcases le_total (1-x i) (x j) with e | e
      · have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i, hi⟩))).2.2
        simp [move, Ne.symm hne, t, min_eq_left e] at hh
      · have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j, hj⟩))).2.1
        simp [move, hne, t, min_eq_right e] at hh

theorem rounding (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∃ s : Set V, (s.ncard : ℝ) ≤ ∑ i, x i ∧ (∑ i, x i) < s.ncard + (1:ℝ) ∧
      2 * ((G.induce s).edgeSet.ncard : ℝ) ≤ B G x x := by
  by_cases hn : 1 < (inside x).card
  · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (inside x).card)
    obtain ⟨j,hj,hji⟩ := exists_mem_ne hn i
    have hh := (le_total (dotAt G x i) (dotAt G x j)).elim
      (step G x hx i j hi hj hji.symm) (step G x hx j i hj hi hji)
    obtain ⟨y,hy,hs,hb,hl⟩ := hh
    obtain ⟨s,a,b,c⟩ := rounding y hy
    exact ⟨s, hs ▸ a, hs ▸ b, c.trans hb⟩
  let s := {i | x i = 1}
  have lo (i : V) : 0 ≤ ind s i := by unfold ind; split <;> norm_num
  have up (i : V) : ind s i ≤ x i := by
    by_cases h : x i = 1
    · simp [ind,s,h]
    simpa [ind,s,h] using (hx i).1
  refine ⟨s, (mass s) ▸ sum_le_sum (fun i _ => up i), ?_, ?_⟩
  · rw [← mass, ← sub_lt_iff_lt_add', ← sum_sub_distrib]
    have eq : ∑ i, (x i - ind s i) = ∑ i ∈ inside x, (x i - ind s i) := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro i _ h
      by_cases h' : x i = 1
      · simp [ind, s, h']
      have := (hx i).1
      have hlt := lt_of_le_of_ne (hx i).2 h'
      simp [inside, hlt] at h
      simp [ind, s, le_antisymm h this]
    rw [eq]
    by_cases h : (inside x).Nonempty
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single_of_mem i hi (by
        intro j hj ne
        exact (ne (card_le_one.mp (le_of_not_gt hn) j hj i hi)).elim)]
      linarith [(mem_filter.mp hi).2.2, lo i]
    simp [not_nonempty_iff_eq_empty.mp h]
  · rw [← count]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ha : 0 ≤ A G i j := by unfold A; split <;> norm_num
    exact mul_le_mul (mul_le_mul_of_nonneg_left (up i) ha) (up j) (lo j)
      (mul_nonneg ha (hx i).1)
termination_by (inside x).card

def Dense : Prop :=
  ∀ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce s).edgeSet.ncard > Fintype.card V ^ 2

lemma lower (hd : Dense G) (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ht : 2 * ∑ i, x i = Fintype.card V) :
    (Fintype.card V : ℝ)^2 < 25 * B G x x := by
  obtain ⟨s,_,h,hb⟩ := rounding G x hx
  have p : Fintype.card V < 2 * s.ncard + 2 := by
    have : (Fintype.card V : ℝ) < 2 * s.ncard + 2 := by linarith
    exact_mod_cast this
  have q : (Fintype.card V : ℝ)^2 < 50 * (G.induce s).edgeSet.ncard := by
    exact_mod_cast hd s (by omega)
  linarith

lemma total : B G (fun _ => 1) (fun _ => 1) = 2 * (G.edgeSet.ncard : ℝ) := by
  have e : ∀ i, dotAt G (fun _ => 1) i = (G.degree i : ℝ) := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp [dotAt, A]
  change ∑ i, ∑ j, A G i j * 1 * 1 = _
  simp only [mul_one]
  have h : ∀ i, ∑ j, A G i j = (G.degree i : ℝ) := by simpa [dotAt] using e
  simp_rw [h]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  simp [edgeFinset, Set.ncard_eq_toFinset_card']

end Sparse
