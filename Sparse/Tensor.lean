import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Sparse.Rounding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Sparse.Tensor
open Finset
abbrev I := Fin 11
abbrev C := Fin 4

def w (i : I) := if i.val < 5 then 3 else if i.val < 10 then 2 else 4

def link (i j : I) : Bool :=
  if i.val = 10 then decide (5 ≤ j.val ∧ j.val < 10)
  else if j.val = 10 then decide (5 ≤ i.val)
  else decide ((i.val < 5 ∨ j.val < 5) ∧
    ((i.val+1)%5 = j.val%5 ∨ (j.val+1)%5 = i.val%5))

abbrev Vertex := (i : I) × C × Fin (w i)
def adj (x y : Vertex) : Prop := link x.1 y.1 ∧ x.2.1 ≠ y.2.1

theorem order : Fintype.card Vertex = 116 := by
  unfold Vertex
  rw [Fintype.card_sigma]
  norm_num [Fin.sum_univ_succ, I, C, w]

theorem graph : (∀ x y, adj x y → adj y x) ∧ (∀ x, ¬ adj x x) ∧
    (∀ x y z, adj x y → adj y z → ¬ adj z x) := by
  have s : ∀ i j, link i j = true → link j i = true := by decide +kernel
  have t : ∀ i j k, link i j = true → link j k = true → link k i = false := by decide +kernel
  exact ⟨fun x y h => ⟨s _ _ h.1,h.2.symm⟩,fun x h => h.2 rfl,
    fun x y z a b c => Bool.false_ne_true ((t _ _ _ a.1 b.1).symm.trans c.1)⟩

def row (i : I) := ∑ j : I, if link i j then w j else 0
theorem rows : ∀ i, row i = 10 := by
  intro i
  fin_cases i <;> norm_num [row, I, Fin.sum_univ_succ, w, link]

def block (mask : I → Bool) (i : I) :=
  if ∃ j, link i j = true ∧ mask j = true then 0
  else if mask i then 4*w i else w i

set_option maxHeartbeats 4000000 in
private theorem table : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
    (if b1 || b4 || b6 || b9 then 0 else if b0 then 12 else 3) +
    (if b0 || b2 || b5 || b7 then 0 else if b1 then 12 else 3) +
    (if b1 || b3 || b6 || b8 then 0 else if b2 then 12 else 3) +
    (if b2 || b4 || b7 || b9 then 0 else if b3 then 12 else 3) +
    (if b0 || b3 || b5 || b8 then 0 else if b4 then 12 else 3) +
    (if b1 || b4 || b10 then 0 else if b5 then 8 else 2) +
    (if b0 || b2 || b10 then 0 else if b6 then 8 else 2) +
    (if b1 || b3 || b10 then 0 else if b7 then 8 else 2) +
    (if b2 || b4 || b10 then 0 else if b8 then 8 else 2) +
    (if b0 || b3 || b10 then 0 else if b9 then 8 else 2) +
    (if b5 || b6 || b7 || b8 || b9 then 0 else if b10 then 16 else 4) ≤ 40 := by decide +kernel

lemma mask_bound (m : I → Bool) : ∑ i, block m i ≤ 40 := by
  have e0 : block m 0 = (if m 1 || m 4 || m 6 || m 9 then 0 else if m 0 then 12 else 3) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e1 : block m 1 = (if m 0 || m 2 || m 5 || m 7 then 0 else if m 1 then 12 else 3) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e2 : block m 2 = (if m 1 || m 3 || m 6 || m 8 then 0 else if m 2 then 12 else 3) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e3 : block m 3 = (if m 2 || m 4 || m 7 || m 9 then 0 else if m 3 then 12 else 3) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e4 : block m 4 = (if m 0 || m 3 || m 5 || m 8 then 0 else if m 4 then 12 else 3) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e5 : block m 5 = (if m 1 || m 4 || m 10 then 0 else if m 5 then 8 else 2) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e6 : block m 6 = (if m 0 || m 2 || m 10 then 0 else if m 6 then 8 else 2) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e7 : block m 7 = (if m 1 || m 3 || m 10 then 0 else if m 7 then 8 else 2) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e8 : block m 8 = (if m 2 || m 4 || m 10 then 0 else if m 8 then 8 else 2) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e9 : block m 9 = (if m 0 || m 3 || m 10 then 0 else if m 9 then 8 else 2) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  have e10 : block m 10 = (if m 5 || m 6 || m 7 || m 8 || m 9 then 0 else if m 10 then 16 else 4) := by
    norm_num [block, I, Fin.exists_fin_succ, link, w, or_assoc]
  simp only [I, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change block m 0 + (block m 1 + (block m 2 + (block m 3 + (block m 4 + (block m 5 + (block m 6 + (block m 7 + (block m 8 + (block m 9 + (block m 10)))))))))) ≤ 40
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  simpa only [add_assoc] using table (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) (m 10)

def Indep (S : I → Finset C) : Prop :=
  ∀ i j, link i j = true → ∀ u ∈ S i, ∀ v ∈ S j, u = v

theorem upper (S : I → Finset C) (h : Indep S) :
    ∑ i, (S i).card * w i ≤ 40 := by
  let m := fun i => decide (1 < (S i).card)
  apply le_trans _ (mask_bound m)
  apply sum_le_sum
  intro i _
  unfold block
  split
  · next he =>
      obtain ⟨j,hj,hc⟩ := he
      have hh : S i = ∅ := by
        by_contra hn
        obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hn
        obtain ⟨v,hv,ne⟩ := exists_mem_ne (of_decide_eq_true hc) u
        exact ne (h i j hj u hu v hv).symm
      simp [hh]
  · split
    · exact Nat.mul_le_mul_right _ (by simpa [C] using card_le_univ (S i))
    · next hn =>
        have hh : (S i).card ≤ 1 := le_of_not_gt (fun e => hn (decide_eq_true e))
        simpa using Nat.mul_le_mul_right (w i) hh

def shadows (i : I) : Finset C := if 5 ≤ i.val ∧ i.val < 10 then univ else ∅
theorem sharp : Indep shadows ∧ (∑ i, (shadows i).card * w i) = 40 := by
  constructor
  · have h : ∀ i j, link i j = true → 5 ≤ i.val → i.val < 10 →
        5 ≤ j.val → j.val < 10 → False := by decide +kernel
    intro i j e u hu v hv
    by_cases hi : 5 ≤ i.val ∧ i.val < 10
    · by_cases hj : 5 ≤ j.val ∧ j.val < 10
      · exact (h i j e hi.1 hi.2 hj.1 hj.2).elim
      simp [shadows,hj] at hv
    simp [shadows,hi] at hu

  · norm_num [shadows, I, C, w, Fin.sum_univ_succ]

def rep (i : I) (c : C) : Vertex := ⟨i,c,⟨0, by unfold w; split_ifs <;> decide⟩⟩

private lemma odd : ∀ a b c d e z : Fin 3, a ≠ z → b ≠ z → c ≠ z → d ≠ z → e ≠ z →
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
  intro a b c d e z
  omega

theorem chromatic :
    (∃ f : Vertex → Fin 4, ∀ x y, adj x y → f x ≠ f y) ∧
    ¬ ∃ f : Vertex → Fin 3, ∀ x y, adj x y → f x ≠ f y := by
  refine ⟨⟨fun x => x.2.1,fun _ _ h => h.2⟩,?_⟩
  rintro ⟨f,h⟩
  have dup (i : I) := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : C => f (rep i c)) (by simp [C])
  choose a b ne eq using dup
  let g := fun i => f (rep i (a i))
  have ok (i j : I) (e : link i j = true) : g i ≠ g j := by
    by_cases ha : a i = a j
    · unfold g
      rw [eq i]
      exact h _ _ ⟨e,fun hh => ne i (ha.trans (Eq.symm hh))⟩
    exact h _ _ ⟨e,ha⟩
  let q := fun i : I => if g i = g 10 then g (i+5) else g i
  have z (i : I) (e : link (i+5) 10 = true) : q i ≠ g 10 := by
    dsimp [q]
    split
    · exact ok _ _ e
    · assumption
  have t (i j : I) (e : link i j = true) (u : link (i+5) j = true)
      (v : link i (j+5) = true) : q i ≠ q j := by
    dsimp [q]
    split_ifs with h₁ h₂
    · exact (ok i j e (h₁.trans h₂.symm)).elim
    · exact ok _ _ u
    · exact ok _ _ v
    · exact ok _ _ e
  exact odd (q 0) (q 1) (q 2) (q 3) (q 4) (g 10) (z 0 rfl) (z 1 rfl)
    (z 2 rfl) (z 3 rfl) (z 4 rfl) (t 0 1 rfl rfl rfl) (t 1 2 rfl rfl rfl)
    (t 2 3 rfl rfl rfl) (t 3 4 rfl rfl rfl) (t 4 0 rfl rfl rfl)

open scoped Classical

def full (S : I → Finset C) : Finset Vertex :=
  univ.sigma fun i => S i ×ˢ (univ : Finset (Fin (w i)))

lemma size (S : I → Finset C) : (full S).card = ∑ i, (S i).card * w i := by
  simp [full, card_sigma]

theorem alpha :
    (∀ T : Finset Vertex, (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) → T.card ≤ 40) ∧
    (∃ T : Finset Vertex, (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) ∧ T.card = 40) := by
  constructor
  · intro T h
    let S := fun i : I => univ.filter fun c : C => ∃ a : Fin (w i), (⟨i,c,a⟩ : Vertex) ∈ T
    have hs : Indep S := by
      intro i j e u hu v hv
      obtain ⟨a,ha⟩ := (mem_filter.mp hu).2
      obtain ⟨b,hb⟩ := (mem_filter.mp hv).2
      exact by_contra (fun he => h _ ha _ hb ⟨e,he⟩)
    have sub : T ⊆ full S := by
      rintro ⟨i,c,a⟩ h'
      simp only [full, S, mem_sigma, mem_univ, mem_product, mem_filter, true_and, and_true]
      exact ⟨a,h'⟩
    exact (card_le_card sub).trans ((size S).symm ▸ upper S hs)
  · refine ⟨full shadows, ?_, (size shadows).trans sharp.2⟩
    rintro ⟨i,c,a⟩ hx ⟨j,d,b⟩ hy e
    simp [full] at hx hy
    exact e.2 (sharp.1 i j e.1 c hx d hy)

lemma into (x : Vertex) (c : C) :
    (∑ i : I, ∑ a : Fin (w i), if adj x ⟨i,c,a⟩ then 1 else 0 : ℕ) =
    if x.2.1 = c then 0 else 10 := by
  by_cases h : x.2.1 = c
  · simp [adj, h]
  simp only [h, ↓reduceIte]
  rw [← rows x.1]
  apply sum_congr rfl
  intro i _
  by_cases e : link x.1 i = true <;> simp [adj,h,e]

theorem regular (x : Vertex) : (univ.filter (adj x)).card = 30 := by
  have hh := sum_boole (R := ℕ) (adj x) univ
  rw [Nat.cast_id] at hh
  rw [← hh, Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [into]
  generalize x.2.1 = c
  fin_cases c <;> norm_num [Fin.sum_univ_succ,C]

def fibre (c : C) := full (fun _ => {c})

lemma fibre_size (c : C) : (fibre c).card = 29 := by
  rw [fibre,size]
  norm_num [Fin.sum_univ_succ, I, w]

lemma ten (x : Vertex) (c : C) (h : x.2.1 ≠ c) :
    ((fibre c).filter (adj x)).card = 10 := by
  have hh := sum_boole (R := ℕ) (adj x) (fibre c)
  rw [Nat.cast_id] at hh
  rw [← hh, fibre, full, Finset.sum_sigma]
  simp_rw [sum_product, sum_singleton]
  simpa [h] using into x c

theorem obstruction (x : Vertex) (c : C) (T : Finset Vertex) (sub : T ⊆ fibre c)
    (ht : T.card = 28) (dis : ∀ y ∈ T, ¬ adj x y) :
    c = x.2.1 ∧ 270 ≤ ∑ y ∈ univ.filter (adj x), (T.filter (adj y)).card := by
  have missing : (fibre c \ T).card = 1 := by rw [card_sdiff_of_subset sub, fibre_size, ht]
  have loss (y : Vertex) : ((fibre c).filter (adj y)).card ≤
      (T.filter (adj y)).card + 1 := by
    have e : (fibre c).filter (adj y) ⊆ T.filter (adj y) ∪ (fibre c \ T) := by
      intro v hv
      have hh := mem_filter.mp hv
      by_cases h : v ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hh.2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hh.1,h⟩)
    exact (card_le_card e).trans ((card_union_le _ _).trans (by rw [missing]))
  have he : c = x.2.1 := by
    by_contra h
    have a : T.filter (adj x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact dis y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have l := loss x
    rw [ten x c (Ne.symm h),a,card_empty] at l
    omega
  refine ⟨he,?_⟩
  have lo : ∑ _y ∈ univ.filter (adj x), (9 : ℕ) = 270 := by simp [regular]
  rw [← lo]
  apply sum_le_sum
  intro y hy
  have e : y.2.1 ≠ c := he ▸ (mem_filter.mp hy).2.2.symm
  have l := loss y
  rw [ten y c e] at l
  omega
end Sparse.Tensor
