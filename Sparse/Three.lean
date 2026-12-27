import Sparse.Scalar
import Sparse.Partition

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sparse

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t u : Set V}

lemma no_candidate [Nonempty V] [Nonempty s] (hd : Dense G)
    (hs : Free G s) (ht : Free G t) (dis : ∀ i ∈ s, i ∉ t)
    (x : ℝ) (p : s → ℝ)
    (d : (t.ncard : ℝ) = Fintype.card V * x)
    (hp : ∀ i : s, dotAt G (ind t) i = Fintype.card V * p i) :
    Penalized (massOf s) x (E p) (E fun i => (p i-E p)^2) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  intro k hk h₁ h₂
  have M : Moments G s t (n*E p) (n^2*E fun i => (p i-E p)^2) := by
    constructor
    · simp_rw [hp]
      rw [← mul_sum,E_sum p,size_eq s]
      unfold n
      ring
    · have eq (i : s) : (dotAt G (ind t) i - n*E p)^2 = n^2*(p i-E p)^2 := by
        rw [hp]
        unfold n
        ring
      simp_rw [eq]
      rw [← mul_sum,E_sum (fun i => (p i-E p)^2),size_eq s]
      ring
  have h₃ : k*(t.ncard-n*E p) ≤ n*(1/2-x) := by
    rw [d]
    unfold n
    linarith only [mul_le_mul_of_nonneg_left h₁ hn.le]
  have h₄ : n*(1/2-x)+k*(n*E p) ≤ s.ncard := by
    rw [← frac_mul s]
    change _ ≤ n*massOf s
    linarith only [mul_le_mul_of_nonneg_left h₂ hn.le]
  have b := affine G hd s t hs ht dis _ _ (n*(1/2-x)) k M (by rw [← size_eq]; positivity)
    (by rw [d]; unfold n; ring) hk h₃ h₄
  apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
  change n^2 < _ at b
  linarith only [b]

omit [Fintype V] in
lemma pair_zero (tri : G.CliqueFree 3) (j : t) (k : u) :
    rect G t u j k = 0 ∨ rect G t u j k = 1 ∧
      ∀ x : s, rect G s t x j = 0 ∨ rect G s u x k = 0 := by
  by_cases h : G.Adj j k
  · refine Or.inr ⟨by simp [rect,A,h],?_⟩
    intro x
    by_cases hj : G.Adj x j
    · have hk : ¬ G.Adj x k := fun he => tri {x.val,j.val,k.val}
        (is3Clique_triple_iff.mpr ⟨hj,he,h⟩)
      simp [rect,A,hk]
    simp [rect,A,hj]
  simp [rect,A,h]

lemma threshold {a b c t : ℝ} (ha : 1/3 ≤ a) (ha' : a < 1/2)
    (_hb : b < 1/2) (bc : c ≤ b) (abc : a+b+c = 1)
    (h : 1 < 50*b*(1/2-b)*t) (ht : 0 ≤ t) :
    8/25 ≤ t ∧ ∃ T : ℝ, 25*a*(1-a)*T = 2 ∧ T ≤ t ∧ T ≤ 1/2 := by
  have e : b*(1/2-b) ≤ a*(1-a)/4 := by
    linarith only [mul_nonneg (show 0 ≤ b-(1-a)/2 by linarith)
      (show 0 ≤ b+(1-a)/2-1/2 by linarith)]
  have l : 1 < 50*(a*(1-a)/4)*t := by
    linarith only [h,mul_le_mul_of_nonneg_right e ht]
  have p : 0 < 25*a*(1-a) := by nlinarith
  refine ⟨?_,2/(25*a*(1-a)),mul_div_cancel₀ _ p.ne', (div_le_iff₀ p).mpr ?_,
    (div_le_iff₀ p).mpr ?_⟩
  · linarith only [l,mul_nonneg (sq_nonneg (a-1/2)) ht]
  · linarith only [l]
  nlinarith

def Near (G : SimpleGraph V) (s t u : Set V) : Prop :=
  err (rect G s t) (density (rect G s t)) + err (rect G s u) (density (rect G s u)) ≤ eps

theorem near_three (h : Three G s t u) (ab : t.ncard ≤ s.ncard)
    (bc : u.ncard ≤ t.ncard) (er : Near G s t u) (hd : Dense G) : ¬ G.CliqueFree 3 := by
  intro tri
  have hn : 0 < (Fintype.card V : ℝ) := by
    linarith only [below_half hd h.fs, Nat.cast_nonneg (α := ℝ) s.ncard]
  have : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hn)
  have st : massOf t ≤ massOf s :=
    div_le_div_of_nonneg_right (by exact_mod_cast ab) hn.le
  have tu : massOf u ≤ massOf t :=
    div_le_div_of_nonneg_right (by exact_mod_cast bc) hn.le
  have abc := partition_mass h hn
  have ha := frac_low hd h.fs
  have hb := frac_low hd h.ft
  have hu : 0 < massOf u := by linarith
  have ht := hu.trans_le tu
  have hs := ht.trans_le st
  have ne (w : Set V) (hw : 0 < massOf w) : Nonempty w := by
    have e : 0 < (Fintype.card w : ℝ) := by rw [size_eq,← frac_mul]; exact mul_pos hn hw
    exact Fintype.card_pos_iff.mp (by exact_mod_cast e)
  have : Nonempty s := ne s hs
  have : Nonempty t := ne t ht
  have : Nonempty u := ne u hu
  have a : 1/3 ≤ massOf s := by linarith
  have b := pair_density hd h.fs h.ft (fun i hi hj => h.st i hj hi) (by linarith)
  have c := pair_density hd h.fs h.fu (fun i hi hj => h.su i hj hi) (by linarith)
  have d := pair_density hd h.ft h.fu (fun i hi hj => h.tu i hj hi) (by linarith)
  have unit (w z : Set V) [Nonempty w] [Nonempty z] :
      density (rect G w z) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨E_nonneg fun i => (row_unit unit_rect i).1, E_le fun i => (row_unit unit_rect i).2⟩
  obtain ⟨lo,T,te,tl,th⟩ := threshold a ha hb tu abc d (unit t u).1
  unfold Near at er
  have pq := density_pair unit_rect unit_rect er lo (pair_zero (s := s) tri)
  obtain ⟨aa,_,_,_,_,_,_,bb⟩ := size_bounds a ha st (tu.trans st) abc b c pq
  obtain ⟨hD,hD',k,hk,hk',left,right,cost⟩ := choose_slope a ha st (tu.trans st) abc b c pq te th
  refine aggregate a ⟨ht.le,by linarith⟩ ⟨hu.le,by linarith⟩ bb unit_rect unit_rect
    (unit s t) (unit s u) er tl th ?_ hk hk' hD hD' left right cost ?_ ?_
  · intro j l
    rcases pair_zero (s := s) tri j l with g|⟨g,f⟩
    · exact Or.inl g
    refine Or.inr ⟨g,?_⟩
    unfold mixed
    have he (x : s) : rect G s t x j * rect G s u x l = 0 := mul_eq_zero.mpr (f x)
    simp_rw [he, E_const]
  · intro x
    apply le_of_mul_le_mul_left _ hn
    rw [← root_mass h]
    linarith only [below_half hd (free_nbhd tri x)]
  · intro x
    exact no_candidate hd h.fs (free_nbhd tri x) (fun i hi e => h.fs _ x.property i hi e)
      _ _ (root_mass h x) (root_codeg h x)

end Sparse
