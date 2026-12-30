import Sparse.Campaign28.Transfer

/-!
A quantitative sufficient condition using several restrictions to nearly
disjoint bipartite components. The examples are motivated by the two
stability models in Norin and Yepremyan, arXiv:1311.5818, Sections 5 and 6.
Ordered edge mass is used throughout.
-/

open Finset SimpleGraph
noncomputable section
namespace SparseHalf
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def mass (x : V → ℝ) := ∑ i, x i

omit [Fintype V] in
lemma adj_range (i j : V) : adj G i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold adj
  split <;> norm_num

lemma form_nonneg {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ form G x y := by
  rw [form_eq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (adj_range G i j).1 (mul_nonneg (hx i) (hy j))

lemma form_right {x y z : V → ℝ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, y i ≤ z i) :
    form G x y ≤ form G x z := by
  rw [form_eq, form_eq]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j) (hx i)) (adj_range G i j).1

lemma form_cap {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    form G x y ≤ mass x * mass y := by
  rw [form_eq, mass, mass, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ =>
    mul_le_of_le_one_left (mul_nonneg (hx i) (hy j)) (adj_range G i j).2

lemma form_remove (x z : V → ℝ) :
    form G (fun i => x i - z i) (fun i => x i - z i) =
    form G x x - form G z x - form G z (fun i => x i - z i) := by
  have H (y : V → ℝ) : form G (fun i => x i - z i) y = form G x y - form G z y := by
    simp only [form, sub_mul, sum_sub_distrib]
  rw [H, form_swap G x, H]

variable {k : ℕ}

/-- A starting weighting R and k pairs. All A cells may be thinned together
while every B cell stays available. A is the smaller side of each pair. -/
structure Slice (V : Type) [Fintype V] (k : ℕ) where
  R : V → ℝ
  A : Fin k → V → ℝ
  B : Fin k → V → ℝ
  cap : ∀ i, R i ∈ Set.Icc (0 : ℝ) 1
  left : ∀ j i, 0 ≤ A j i
  right : ∀ j i, 0 ≤ B j i
  room : ∀ i, (∑ j, A j i) ≤ R i
  retain : ∀ j i, B j i ≤ R i - ∑ l, A l i
  order : ∀ j, mass (A j) ≤ mass (B j)

namespace Slice
variable (S : Slice V k)
def a (j : Fin k) := mass (S.A j)
def b (j : Fin k) := mass (S.B j)
def t (j : Fin k) := S.a j + S.b j
def L := ∑ j, S.t j
def Y := mass S.R - S.L
def E (j : Fin k) := form G (S.A j) (S.B j)

/-- In an actual partition, twice the extra edges minus half the missing edges. -/
def error := form G S.R S.R - 2 * ∑ j, S.E G j -
    (∑ j, (S.a j * S.b j - S.E G j)) / 2

def drop (p : Fin k → ℝ) (i : V) := ∑ j, p j * S.A j i

lemma drop_form (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (x : V → ℝ) (hx : ∀ j i, S.B j i ≤ x i) :
    ∑ j, p j * S.E G j ≤ form G (S.drop p) x := by
  calc
    _ ≤ ∑ j, p j * form G (S.A j) x :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (form_right G (S.left j) (hx j)) (hp j)
    _ = _ := by
      simp only [form, drop, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

/-- Retain all of the larger side, and remove (t-d)/2 on the smaller side. -/
def Fits (d : ℝ) : Prop := ∀ j, 0 ≤ S.t j - d ∧ 2 * (S.t j - d) ≤ 3 * S.a j

lemma price (d : ℝ) (h : S.Fits d) :
    ∃ x : V → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      2 * mass x = 2 * S.Y + S.L + k * d ∧
      form G x x ≤ S.error G + (S.L * d - ∑ j, (S.a j - S.b j)^2) / 2 := by
  have H : ∀ j, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 3/4 ∧ 2 * p * S.a j = S.t j - d := by
    intro j
    have ha : 0 ≤ S.a j := sum_nonneg fun i _ => S.left j i
    rcases ha.eq_or_lt with he | hp
    · exact ⟨0, le_rfl, by norm_num, by linarith [(h j).1, (h j).2]⟩
    refine ⟨(S.t j - d) / (2 * S.a j), div_nonneg (h j).1 (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith [(h j).2]), ?_⟩
    field_simp
  choose p hp hu he using H
  have hdrop (i : V) : S.drop p i ≤ ∑ j, S.A j i :=
    sum_le_sum fun j _ => mul_le_of_le_one_left (S.left j i) (by linarith [hu j])
  let x (i : V) := S.R i - S.drop p i
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    exact ⟨sub_nonneg.mpr ((hdrop i).trans (S.room i)),
      (sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (hp j) (S.left j i))).trans (S.cap i).2⟩
  · have hm : 2 * mass (S.drop p) = S.L - k * d := by
      unfold mass drop
      rw [sum_comm]
      simp only [← mul_sum]
      rw [mul_sum]
      have hsum : ∀ j, 2 * (p j * ∑ i, S.A j i) = S.t j - d := fun j => by
        rw [← mul_assoc]; exact he j
      simp only [hsum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, L]
    have hm' : mass x = mass S.R - mass (S.drop p) := sum_sub_distrib _ _
    unfold Y
    linarith
  · have hr (j : Fin k) (i : V) : S.B j i ≤ S.R i :=
      (S.retain j i).trans (sub_le_self _ (sum_nonneg fun l _ => S.left l i))
    have hx (j : Fin k) (i : V) : S.B j i ≤ x i :=
      (S.retain j i).trans (sub_le_sub_left (hdrop i) _)
    have hbound : ∀ j, 2 * S.E G j - 2 * (p j * S.E G j) ≤
        (S.t j * d - (S.a j - S.b j)^2 - (S.a j * S.b j - S.E G j)) / 2 := by
      intro j
      have hmissing : S.E G j ≤ S.a j * S.b j := form_cap G (S.left j) (S.right j)
      have horder : S.a j ≤ S.b j := S.order j
      have h1 := mul_nonneg (sub_nonneg.mpr (hu j)) (sub_nonneg.mpr hmissing)
      have h2 := mul_nonneg (h j).1 (sub_nonneg.mpr horder)
      have h3 := congrArg (fun r : ℝ => r * S.b j) (he j)
      unfold t at h2 h3 ⊢
      linarith only [h1,h2,h3]
    have hsum := sum_le_sum (s := univ) (fun j _ => hbound j)
    simp only [sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul] at hsum
    unfold x
    rw [form_remove]
    unfold error L
    rw [sum_sub_distrib]
    linarith only [hsum, S.drop_form G p hp S.R hr, S.drop_form G p hp x hx]

end Slice

def Good : Prop := ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧
  50 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2

lemma good_of_weight (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hm : 2 * mass x = (Fintype.card V : ℝ))
    (hf : form G x x ≤ (Fintype.card V : ℝ)^2 / 25) : Good G := by
  have hc : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ mass x := by
    refine le_trans (Nat.cast_div_le (n := 2)) ?_
    push_cast
    linarith
  obtain ⟨s, hs, he⟩ := round_down G x hx _ hc
  refine ⟨s, by omega, ?_⟩
  have h : 50 * ((G.induce s).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by linarith
  exact_mod_cast h

lemma five_slices (S : Fin 5 → Slice V k) (d : Fin 5 → ℝ)
    (hfit : ∀ i, (S i).Fits (d i))
    (hm : ∀ i, 2 * (S i).Y + (S i).L + k * d i = (Fintype.card V : ℝ))
    (hc : ∑ i, ((S i).error G + ((S i).L * d i -
        ∑ j, ((S i).a j - (S i).b j)^2) / 2) ≤ (Fintype.card V : ℝ)^2 / 5) : Good G := by
  by_contra hn
  have h (i : Fin 5) : (Fintype.card V : ℝ)^2 / 25 < (S i).error G +
      ((S i).L * d i - ∑ j, ((S i).a j - (S i).b j)^2) / 2 := by
    obtain ⟨x, hx, hmx, hfx⟩ := (S i).price G _ (hfit i)
    exact lt_of_not_ge fun h => hn (good_of_weight G x hx (hmx.trans (hm i)) (hfx.trans h))
  have hs := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith

/-- Petersen-type certificate. In the template, each of ten core classes
occurs three times, each exceptional class once. Positive extra edges
are allowed against the missing-edge credit and the exceptional mass. -/
theorem petersen (S : Fin 5 → Slice V 3)
    (hy : ∀ i, 0 ≤ (S i).Y)
    (hl : ∀ i, (Fintype.card V : ℝ) / 2 ≤ (S i).L)
    (ht : ∑ i, (S i).L = 3 * ((Fintype.card V : ℝ) - ∑ i, (S i).Y))
    (hf : ∀ i, (S i).Fits (((Fintype.card V : ℝ) - 2 * (S i).Y - (S i).L) / 3))
    (herr : ∑ i, (S i).error G ≤ (Fintype.card V : ℝ) * (∑ i, (S i).Y) / 15) : Good G := by
  let n : ℝ := Fintype.card V
  apply five_slices G S _ hf
  · intro i
    push_cast
    ring
  · have H (i : Fin 5) : ((S i).L * ((n - 2 * (S i).Y - (S i).L) / 3) -
        ∑ j, ((S i).a j - (S i).b j)^2) / 2 ≤
        3 * n^2 / 50 - n * (S i).L / 30 - n * (S i).Y / 6 := by
      have h := mul_nonneg (hy i) (sub_nonneg.mpr (hl i))
      change 0 ≤ (S i).Y * ((S i).L - n/2) at h
      linarith only [h, sq_nonneg ((S i).L - 3*n/5),
        show 0 ≤ ∑ j, ((S i).a j - (S i).b j)^2 from sum_nonneg fun _ _ => sq_nonneg _]
    rw [sum_add_distrib]
    apply le_trans (add_le_add herr (sum_le_sum (s := univ) fun i _ => H i))
    simp only [sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ht, n]
    push_cast
    linarith

/-- Pentagon-type certificate. Take Y to be one part, and the two
non-neighbouring parts of Y as the pair. Every class then contributes
once to Y and twice to the paired cells, including in the second moment. -/
theorem pentagon (S : Fin 5 → Slice V 1)
    (hy : ∑ i, (S i).Y = (Fintype.card V : ℝ))
    (hl : ∑ i, (S i).L = 2 * (Fintype.card V : ℝ))
    (hsq : 2 * (∑ i, (S i).Y ^ 2) ≤ ∑ i, ((S i).a 0 ^ 2 + (S i).b 0 ^ 2))
    (hf : ∀ i, (S i).Fits ((Fintype.card V : ℝ) - 2 * (S i).Y - (S i).L))
    (herr : ∑ i, (S i).error G ≤ 0) : Good G := by
  let n : ℝ := Fintype.card V
  apply five_slices G S _ hf
  · intro i
    push_cast
    ring
  · have H (i : Fin 5) : ((S i).L * (n - 2 * (S i).Y - (S i).L) -
        ∑ j, ((S i).a j - (S i).b j)^2) / 2 ≤
        4 * n^2 / 25 + n * (S i).L / 10 - 4 * n * (S i).Y / 5 + (S i).Y^2 -
          ((S i).a 0 ^ 2 + (S i).b 0 ^ 2) / 2 := by
      have hL : (S i).L = (S i).a 0 + (S i).b 0 := by simp [Slice.L, Slice.t]
      rw [hL, Fin.sum_univ_one]
      linarith only [sq_nonneg ((S i).Y + (S i).a 0 - 2*n/5),
        sq_nonneg ((S i).Y + (S i).b 0 - 2*n/5)]
    rw [sum_add_distrib]
    apply le_trans (add_le_add herr (sum_le_sum (s := univ) fun i _ => H i))
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hy, hl, n]
    push_cast
    rw [sum_add_distrib] at hsq
    linarith

end SparseHalf
