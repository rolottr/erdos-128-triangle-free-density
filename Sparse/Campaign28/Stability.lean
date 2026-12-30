import Sparse.Campaign28.Matching

/-!
Vertexwise sufficient conditions for the two stability arguments.
R, A, B may be characteristic functions of ordinary cells.
Each quantity below counts oriented pairs, with multiplicity across restrictions.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf
variable {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)

namespace Slice
variable (s : Slice V k)
def paired (u v : V) := ∑ j, (s.A j u * s.B j v + s.B j u * s.A j v)

lemma paired_symm (u v : V) : s.paired u v = s.paired v u := by
  apply sum_congr rfl
  intros
  ring

lemma paired_nonneg (u v : V) : 0 ≤ s.paired u v :=
  sum_nonneg fun j _ => add_nonneg
    (mul_nonneg (s.left j u) (s.right j v)) (mul_nonneg (s.right j u) (s.left j v))

lemma paired_sum : ∑ u, ∑ v, s.paired u v = 2 * ∑ j, s.a j * s.b j := by
  have H (u : V) : ∑ v, s.paired u v =
      ∑ j, (s.A j u * s.b j + s.B j u * s.a j) := by
    unfold paired
    rw [sum_comm]
    simp only [sum_add_distrib, ← mul_sum, a, b, mass]
  simp_rw [H]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  unfold a b mass
  ring

lemma edge_sum : ∑ u, ∑ v, adj G u v * s.paired u v = 2 * ∑ j, s.E G j := by
  simp only [paired, mul_sum]
  rw [show (∑ u, ∑ v, ∑ j, adj G u v * (s.A j u * s.B j v + s.B j u * s.A j v)) =
      ∑ j, ∑ u, ∑ v, adj G u v * (s.A j u * s.B j v + s.B j u * s.A j v) by
    rw [sum_comm (f := fun j u => ∑ v, adj G u v * (s.A j u * s.B j v + s.B j u * s.A j v))]
    exact sum_congr rfl fun _ _ => sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [mul_add, sum_add_distrib, ← form_eq]
  rw [form_swap G (s.B j)]
  unfold E
  ring

lemma error_pairs : s.error G = ∑ u, ∑ v,
    (adj G u v * (s.R u * s.R v - s.paired u v) - (1 - adj G u v) * s.paired u v / 4) := by
  simp only [mul_sub, sub_mul, one_mul, sum_sub_distrib, ← sum_div, ← form_eq,
    s.edge_sum G, s.paired_sum]
  unfold error
  rw [sum_sub_distrib]
  ring

end Slice

namespace Local
variable (S : Fin 5 → Slice V k)
def extra (u v : V) := adj G u v * ∑ i, ((S i).R u * (S i).R v - (S i).paired u v)
def missing (u v : V) := (1 - adj G u v) * ∑ i, (S i).paired u v

lemma symmetry (u v : V) :
    extra G S u v = extra G S v u ∧ missing G S u v = missing G S v u := by
  have ha : adj G u v = adj G v u := by
    by_cases h : G.Adj u v
    · simp [adj, h, h.symm]
    · simp [adj, h, mt Adj.symm h]
  have hc : ∀ i, (S i).R u * (S i).R v = (S i).R v * (S i).R u := fun _ => mul_comm _ _
  simp only [extra, missing, ha, Slice.paired_symm _ u v, hc, and_self]

lemma balance : ∑ i, (S i).error G =
    ∑ u, ∑ v, (extra G S u v - missing G S u v / 4) := by
  simp_rw [Slice.error_pairs]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [extra, missing, mul_sum, mul_sub, sum_sub_distrib, ← sum_div]

/-- A set of exceptional vertices meeting every extra edge. Each such vertex
pays four units per extra incidence with missing incidences to the unaffected
vertices. A nonnegative allowance can cover the remaining charge. -/
structure Repair (w y : V → ℝ) : Prop where
  range : ∀ u, w u ∈ Set.Icc (0 : ℝ) 1
  nonneg : ∀ u, 0 ≤ y u
  cover : ∀ u v, extra G S u v ≤ (w u + w v) * extra G S u v
  local_cost : ∀ u, w u * (4 * ∑ v, extra G S u v -
    ∑ v, (1 - w v) * missing G S u v) ≤ 2 * (Fintype.card V : ℝ) * y u / 15

theorem error_bound (w y : V → ℝ) (h : Repair G S w y) :
    ∑ i, (S i).error G ≤ (Fintype.card V : ℝ) * mass y / 15 := by
  let f (u v : V) := w u * (extra G S u v - (1 - w v) * missing G S u v / 4)
  have hp (u v : V) : extra G S u v - missing G S u v / 4 ≤ f u v + f v u := by
    have hm : 0 ≤ missing G S u v := mul_nonneg (sub_nonneg.mpr (adj_range G u v).2)
      (sum_nonneg fun i _ => (S i).paired_nonneg u v)
    have h1 := mul_nonneg (mul_nonneg (h.range u).1 (h.range v).1) hm
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.range u).2)
      (sub_nonneg.mpr (h.range v).2)) hm
    unfold f
    rw [(symmetry G S v u).1, (symmetry G S v u).2]
    linarith only [h1,h2,h.cover u v]
  have hs : ∑ u, ∑ v, f u v ≤ (Fintype.card V : ℝ) * mass y / 30 := by
    unfold mass
    rw [mul_sum, sum_div]
    refine sum_le_sum fun u _ => ?_
    unfold f
    rw [← mul_sum, sum_sub_distrib, ← sum_div]
    linarith only [h.local_cost u]
  rw [balance]
  apply le_trans (sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ => hp u v)
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun u v => f v u)]
  linarith

/-- The conservative constants for the explicit near-template application. -/
structure Defects (w y : V → ℝ) : Prop where
  range : ∀ u, w u = 0 ∨ w u = 1
  nonneg : ∀ u, 0 ≤ y u
  cover : ∀ u v, extra G S u v ≤ (w u + w v) * extra G S u v
  leak : ∀ u, w u = 1 → ∑ v, extra G S u v ≤ 1056 * (Fintype.card V : ℝ) / 100000
  loss : ∀ u, w u = 1 → y u = 1 ∨
    4623 * (Fintype.card V : ℝ) / 100000 ≤ ∑ v, (1 - w v) * missing G S u v

lemma repair (w y : V → ℝ) (h : Defects G S w y) : Repair G S w y := by
  refine ⟨fun u => ?_, h.nonneg, h.cover, fun u => ?_⟩
  · rcases h.range u with he | he <;> simp [he]
  · have hn : 0 ≤ 2 * (Fintype.card V : ℝ) * y u / 15 :=
      div_nonneg (mul_nonneg (by positivity) (h.nonneg u)) (by norm_num)
    rcases h.range u with he | he
    · simpa only [he, zero_mul] using hn
    rw [he, one_mul]
    rcases h.loss u he with hy | hy
    · have hmiss : 0 ≤ ∑ v, (1 - w v) * missing G S u v := by
        apply sum_nonneg
        intro v _
        apply mul_nonneg
        · rcases h.range v with hv | hv <;> simp [hv]
        exact mul_nonneg (sub_nonneg.mpr (adj_range G u v).2)
          (sum_nonneg fun i _ => (S i).paired_nonneg u v)
      rw [hy]
      linarith [h.leak u he, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    · linarith [h.leak u he, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem near_petersen (P : Fin 5 → Slice V 3) (w y : V → ℝ)
    (h : Defects G P w y)
    (hy : ∀ i, (P i).Y ∈ Set.Icc (0 : ℝ) ((Fintype.card V : ℝ) / 50000))
    (hm : mass y = ∑ i, (P i).Y)
    (ht : ∑ i, (P i).L = 3 * ((Fintype.card V : ℝ) - ∑ i, (P i).Y))
    (ha : ∀ i j, 92 * (Fintype.card V : ℝ) / 1000 ≤ (P i).a j)
    (hb : ∀ i j, (P i).b j ≤ 108 * (Fintype.card V : ℝ) / 1000) :
    Good G := by
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  have hlo (i : Fin 5) (j : Fin 3) : 184 * (Fintype.card V : ℝ) / 1000 ≤ (P i).t j := by
    have ho : (P i).a j ≤ (P i).b j := (P i).order j
    unfold Slice.t
    linarith [ha i j]
  have hhi (i : Fin 5) (j : Fin 3) : (P i).t j ≤ 216 * (Fintype.card V : ℝ) / 1000 := by
    have ho : (P i).a j ≤ (P i).b j := (P i).order j
    unfold Slice.t
    linarith [hb i j]
  have hl (i : Fin 5) : (P i).L ∈ Set.Icc (552 * (Fintype.card V : ℝ) / 1000)
      (648 * (Fintype.card V : ℝ) / 1000) := by
    unfold Slice.L
    rw [Fin.sum_univ_three]
    constructor <;> linarith [hlo i 0, hlo i 1, hlo i 2, hhi i 0, hhi i 1, hhi i 2]
  apply petersen G P (fun i => (hy i).1) (fun i => by linarith [(hl i).1]) ht
  · intro i j
    constructor <;> linarith [hlo i j, hhi i j, ha i j, (hl i).1, (hl i).2, (hy i).1, (hy i).2]
  · rw [← hm]
    exact error_bound G P w y (repair G P w y h)

theorem near_pentagon (P : Fin 5 → Slice V 1) (w : V → ℝ)
    (h : Defects G P w (fun _ => 0))
    (hy : ∑ i, (P i).Y = (Fintype.card V : ℝ))
    (ht : ∑ i, (P i).L = 2 * (Fintype.card V : ℝ))
    (hs : 2 * (∑ i, (P i).Y ^ 2) ≤ ∑ i, ((P i).a 0 ^ 2 + (P i).b 0 ^ 2))
    (hz : ∀ i, (P i).Y ∈ Set.Icc (192 * (Fintype.card V : ℝ) / 1000)
      (208 * (Fintype.card V : ℝ) / 1000))
    (ha : ∀ i, 192 * (Fintype.card V : ℝ) / 1000 ≤ (P i).a 0)
    (hb : ∀ i, (P i).b 0 ≤ 208 * (Fintype.card V : ℝ) / 1000) :
    Good G := by
  apply pentagon G P hy ht hs
  · intro i j
    have ho : (P i).a 0 ≤ (P i).b 0 := (P i).order 0
    rw [Subsingleton.elim j 0, Slice.L, Fin.sum_univ_one, Slice.t]
    constructor <;> linarith [ha i, hb i, (hz i).1, (hz i).2]
  · simpa [mass] using error_bound G P w _ (repair G P _ _ h)

end Local
end SparseHalf
