import Sparse.Campaign28.Stability
import Sparse.Campaign28.Independent

/-!
Quantitative pentagon stability. The neighborhood is measured in vertex
deletions, as in Norin and Yepremyan (arXiv:1311.5818). We use the five
paired restrictions from Matching and a charge for non-template edges.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Penta
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)
abbrev I := Fin 5

def near (i j : I) := i + 1 = j ∨ j + 1 = i
instance (i j : I) : Decidable (near i j) := by unfold near; infer_instance

def one (i j : I) : ℕ := if j = i then 1 else 0
def all3 (i j : I) := one i j + one (i+2) j + one (i+3) j
def link (i a b : I) :=
    one (i+2) a * one (i+3) b + one (i+3) a * one (i+2) b

lemma all3_le : ∀ i j, all3 i j ≤ 1 := by decide
lemma sums : ∀ a b,
    (∑ i, link i a b) = (if near a b then 1 else 0) ∧
    (∑ i, all3 i a * all3 i b) ≤ (if near a b then 1 else 3) := by decide

variable (c : V → I)
def part (i : I) (x : V) : ℝ := one i (c x)
def size (i : I) := mass (part c i)

lemma size_eq (i : I) : size c i = (({x | c x = i} : Set V).ncard : ℝ) := by
  rw [← mass_mark]
  unfold size
  have he : part c i = mark {x | c x = i} := by
    funext x
    by_cases h : c x = i <;> simp [part,one,mark,h]
  rw [he]

lemma total : ∑ i, size c i = (Fintype.card V : ℝ) := by
  unfold size mass
  rw [sum_comm]
  simp [part,one]

lemma rotation (f : I → ℝ) (j : I) : ∑ i, f (i+j) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight j) f

def triple (i : I) (x : V) : ℝ := all3 i (c x)

omit [Fintype V] in
lemma triple_eq (i : I) (x : V) :
    triple c i x = part c i x + part c (i+2) x + part c (i+3) x := by
  simp [triple,all3,part]

lemma triple_sum (i : I) :
    mass (triple c i) = size c i + size c (i+2) + size c (i+3) := by
  simp only [size, mass, triple_eq, sum_add_distrib]

lemma make (i : I) : ∃ S : Slice V 1, S.R = triple c i ∧
    ((S.A 0 = part c (i+2) ∧ S.B 0 = part c (i+3)) ∨
     (S.A 0 = part c (i+3) ∧ S.B 0 = part c (i+2))) := by
  have ht (x : V) : triple c i x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Nat.cast_nonneg _,by unfold triple; exact_mod_cast all3_le i (c x)⟩
  have hp (j : I) (x : V) : 0 ≤ part c j x := Nat.cast_nonneg _
  rcases le_total (size c (i+2)) (size c (i+3)) with h|h
  · refine ⟨⟨triple c i,fun _ => part c (i+2),fun _ => part c (i+3), ht,
      fun _ => hp _, fun _ => hp _, ?_, ?_, fun _ => h⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · intro x
      rw [Fin.sum_univ_one,triple_eq]
      linarith [hp i x,hp (i+3) x]
    · intro j x
      rw [Fin.sum_univ_one,triple_eq]
      linarith [hp i x]
  · refine ⟨⟨triple c i,fun _ => part c (i+3),fun _ => part c (i+2), ht,
      fun _ => hp _, fun _ => hp _, ?_, ?_, fun _ => h⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩
    · intro x
      rw [Fin.sum_univ_one,triple_eq]
      linarith [hp i x,hp (i+2) x]
    · intro j x
      rw [Fin.sum_univ_one,triple_eq]
      linarith [hp i x]
def bad (x y : V) : ℕ := if G.Adj x y ∧ ¬ near (c x) (c y) then 1 else 0
def lost (x y : V) : ℕ := if near (c x) (c y) ∧ ¬ G.Adj x y then 1 else 0

lemma price (S : I → Slice V 1) (hr : ∀ i, (S i).R = triple c i)
    (hp : ∀ i, (((S i).A 0 = part c (i+2) ∧ (S i).B 0 = part c (i+3)) ∨
     ((S i).A 0 = part c (i+3) ∧ (S i).B 0 = part c (i+2))))
    (he : 12 * (∑ x, ∑ y, bad G c x y) ≤ ∑ x, ∑ y, lost G c x y) :
    ∑ i, (S i).error G ≤ 0 := by
  have H (x y : V) :
      Local.extra G S x y - Local.missing G S x y / 4 ≤
      (12 * (bad G c x y : ℝ) - (lost G c x y : ℝ)) / 4 := by
    have hl (i : I) : (S i).paired x y = (link i (c x) (c y) : ℝ) := by
      unfold Slice.paired
      rw [Fin.sum_univ_one]
      rcases hp i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> simp [link,part,add_comm]
    have hs : ∑ i, triple c i x * triple c i y ≤ (if near (c x) (c y) then 1 else 3 : ℝ) := by
      unfold triple
      exact_mod_cast (sums (c x) (c y)).2
    have hl' : ∑ i, (S i).paired x y = (if near (c x) (c y) then 1 else 0 : ℝ) := by
      simp only [hl]
      exact_mod_cast (sums (c x) (c y)).1
    unfold Local.extra Local.missing
    rw [sum_sub_distrib,hl']
    simp only [hr]
    by_cases h : G.Adj x y <;> by_cases he' : near (c x) (c y) <;>
      simp [bad,lost,adj,h,he'] at hs ⊢ <;> linarith
  rw [Local.balance]
  refine le_trans (sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => H x y) ?_
  simp only [← sum_div, sum_sub_distrib, ← mul_sum]
  have h' : (12 : ℝ) * (∑ x, ∑ y, (bad G c x y : ℝ)) ≤ ∑ x, ∑ y, (lost G c x y : ℝ) := by
    exact_mod_cast he
  linarith

theorem stability (hs : ∀ i, 19 * (Fintype.card V : ℝ) ≤ 100 * size c i ∧
      100 * size c i ≤ 21 * (Fintype.card V : ℝ))
    (he : 12 * (∑ x, ∑ y, bad G c x y) ≤ ∑ x, ∑ y, lost G c x y) : Good G := by
  choose S hr hp using make c
  have hab (i : I) : ((S i).a 0 = size c (i+2) ∧ (S i).b 0 = size c (i+3)) ∨
      ((S i).a 0 = size c (i+3) ∧ (S i).b 0 = size c (i+2)) := by
    rcases hp i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left; simp [Slice.a, Slice.b, size,h₁,h₂]
    · right; simp [Slice.a, Slice.b, size,h₁,h₂]
  have hl (i : I) : (S i).L = size c (i+2) + size c (i+3) := by
    simp only [Slice.L,Slice.t,Fin.sum_univ_one]
    rcases hab i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]; ring
  have hy (i : I) : (S i).Y = size c i := by
    rw [Slice.Y,hr,hl,triple_sum]; ring
  apply pentagon G S
  · simp only [hy,total]
  · simp only [hl,sum_add_distrib,rotation,total,two_mul]
  · have H (i : I) : ((S i).a 0 ^ 2 + (S i).b 0 ^ 2) =
        size c (i+2) ^ 2 + size c (i+3) ^ 2 := by
      rcases hab i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]; ring
    simp only [H,hy,sum_add_distrib,two_mul]
    rw [rotation (fun i => size c i ^ 2) 2,rotation (fun i => size c i ^ 2) 3]
  · intro i j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj,Slice.t,hl,hy]
    rcases hab i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> constructor <;>
      linarith [(hs i).1,(hs i).2,(hs (i+2)).1,(hs (i+2)).2,(hs (i+3)).1,(hs (i+3)).2]
  · exact price G c S hr hp he

end SparseHalf.Penta
