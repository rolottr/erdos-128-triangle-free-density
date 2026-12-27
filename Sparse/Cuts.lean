import Sparse.Rounding
import Mathlib.Tactic.FinCases

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sparse
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def same {C : Type} [DecidableEq C] (f : V → C) : ℝ :=
  ∑ i, ∑ j, if f i = f j then A G i j else 0

def side (f : V → Bool) (b : Bool) (i : V) : ℝ := if f i = b then 1 else 0

lemma cut_identity (f : V → Bool) (b : Bool) (k : ℝ) :
    let x := fun i => k * side f b i
    (2-k) * B G x x + k * B G (fun i => 1 - x i) (fun i => 1 - x i) =
      k * (1-k) * B G (fun _ => 1) (fun _ => 1) + k^2 * same G f := by
  dsimp only [B, same]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold side
  cases b <;> cases f i <;> cases f j <;> norm_num <;> ring

def Balanced (f : V → Bool) : Prop :=
  2 * ∑ i, side f true i = (Fintype.card V : ℝ)

lemma cut (hd : Dense G) (f : V → Bool) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ (Balanced f → k = 1) ∧
    2 * (Fintype.card V : ℝ)^2 <
    25 * (k * (1-k) * (2 * G.edgeSet.ncard) + k^2 * same G f) := by
  have hn : (0 : ℝ) < Fintype.card V := by
    by_contra! hh
    have hz : Fintype.card V = 0 := by exact_mod_cast le_antisymm hh (Nat.cast_nonneg _)
    have h := lower G hd (fun _ => 0) (by simp) (by simp [hz])
    simp [hz, B] at h
  have sum : (∑ i, side f true i) + (∑ i, side f false i) = (Fintype.card V : ℝ) := by
    rw [← sum_add_distrib]
    have eq (i : V) : side f true i + side f false i = 1 := by
      unfold side
      cases f i <;> norm_num
    simp [eq]
  obtain ⟨b,hb⟩ : ∃ b, (Fintype.card V : ℝ) ≤ 2 * ∑ i, side f b i := by
    by_cases h : (Fintype.card V : ℝ) ≤ 2 * ∑ i, side f true i
    · exact ⟨true,h⟩
    exact ⟨false, by linarith⟩
  let k := (Fintype.card V : ℝ) / (2 * ∑ i, side f b i)
  have hp := hn.trans_le hb
  have hk : 0 < k := div_pos hn hp
  have hk' : k ≤ 1 := (div_le_one hp).mpr hb
  let x := fun i => k * side f b i
  have hx (i : V) : x i ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [x,side]
    split <;> simp [hk.le,hk']
  have ht : 2 * ∑ i, x i = Fintype.card V := by
    dsimp only [x]
    rw [← mul_sum, mul_left_comm, div_mul_cancel₀ _ hp.ne']
  have h₁ := lower G hd x hx ht
  have h₂ := lower G hd (fun i => 1 - x i)
    (fun i => ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩)
    (by rw [sum_sub_distrib]; simp; linarith)
  refine ⟨k,hk,hk',?_,?_⟩
  · intro h
    unfold Balanced at h
    apply (div_eq_one_iff_eq hp.ne').mpr
    cases b <;> linarith
  · rw [← total, ← cut_identity]
    change _ < 25 * ((2-k) * B G x x + k * B G (fun i => 1-x i) (fun i => 1-x i))
    linarith only [mul_lt_mul_of_pos_left h₁ (show 0 < 2-k by linarith),
      mul_lt_mul_of_pos_left h₂ hk]

def c₁ (c : Fin 4) : Bool := decide (c.val < 2)
def c₂ (c : Fin 4) : Bool := decide (c.val % 2 = 0)
def c₃ (c : Fin 4) : Bool := decide (c.val = 0 ∨ c.val = 3)

lemma three (f : V → Fin 4) :
    same G (c₁ ∘ f) + same G (c₂ ∘ f) + same G (c₃ ∘ f) =
    2 * G.edgeSet.ncard + 2 * same G f := by
  rw [← total]
  simp only [same, B, mul_sum, ← sum_add_distrib, Function.comp_apply, mul_one]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have key (a b : Fin 4) (z : ℝ) :
      ((if c₁ a = c₁ b then z else 0) + (if c₂ a = c₂ b then z else 0)) +
      (if c₃ a = c₃ b then z else 0) = z + 2 * (if a = b then z else 0) := by
    fin_cases a <;> fin_cases b <;> norm_num [c₁,c₂,c₃] <;> ring
  exact key (f i) (f j) (A G i j)

theorem cut_bound (hd : Dense G) (f : V → Fin 4) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧
      (Balanced (c₁ ∘ f) → Balanced (c₂ ∘ f) → Balanced (c₃ ∘ f) → k = 1) ∧
      3 * (Fintype.card V : ℝ)^2 <
        25 * ((3*k - 2*k^2) * G.edgeSet.ncard + k^2 * same G f) := by
  obtain ⟨g,hg,hb⟩ : ∃ g : V → Bool,
      3 * same G g ≤ 2 * G.edgeSet.ncard + 2 * same G f ∧
      (Balanced (c₁ ∘ f) → Balanced (c₂ ∘ f) → Balanced (c₃ ∘ f) → Balanced g) := by
    have h := three G f
    by_cases h₁ : 3 * same G (c₁ ∘ f) ≤ 2 * G.edgeSet.ncard + 2 * same G f
    · exact ⟨_,h₁,fun a _ _ => a⟩
    by_cases h₂ : 3 * same G (c₂ ∘ f) ≤ 2 * G.edgeSet.ncard + 2 * same G f
    · exact ⟨_,h₂,fun _ b _ => b⟩
    exact ⟨c₃ ∘ f, by linarith, fun _ _ c => c⟩
  obtain ⟨k,hk,hk',hbal,h⟩ := cut G hd g
  exact ⟨k,hk,hk',fun a b c => hbal (hb a b c),
    by linarith only [h, mul_le_mul_of_nonneg_left hg (sq_nonneg k)]⟩

theorem defect (hd : Dense G) (f : V → Fin 4) :
    8 * (Fintype.card V : ℝ)^2 < 75 * G.edgeSet.ncard + 200/3 * same G f := by
  obtain ⟨k,hk,hk',_,h⟩ := cut_bound G hd f
  have hp : 0 ≤ same G f := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    unfold A
    split_ifs <;> norm_num
  linarith only [h, mul_nonneg (sq_nonneg (4*k-3)) (Nat.cast_nonneg (α := ℝ) G.edgeSet.ncard),
    mul_nonneg (show 0 ≤ 1-k^2 by nlinarith) hp]

lemma proper (f : V → Fin 4) (hf : ∀ i j, G.Adj i j → f i ≠ f j) :
    same G f = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : G.Adj i j
  · simp [hf i j h]
  simp [A,h]

theorem four (hd : Dense G) (f : V → Fin 4) (hf : ∀ i j, G.Adj i j → f i ≠ f j) :
    8 * Fintype.card V ^ 2 < 75 * G.edgeSet.ncard := by
  have h := defect G hd f
  rw [proper G f hf, mul_zero, add_zero] at h
  exact_mod_cast h

theorem balanced_four (hd : Dense G) (f : V → Fin 4) (hf : ∀ i j, G.Adj i j → f i ≠ f j)
    (a : Balanced (c₁ ∘ f)) (b : Balanced (c₂ ∘ f)) (c : Balanced (c₃ ∘ f)) :
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  obtain ⟨k,_,_,hb,h⟩ := cut_bound G hd f
  rw [hb a b c, proper G f hf] at h
  norm_num at h
  exact_mod_cast h

def crossing (f : V → Bool) : ℝ := G.edgeSet.ncard - same G f / 2

theorem max_cut (hd : Dense G) (f : V → Bool) :
    4 * (Fintype.card V : ℝ)^2 * crossing G f < 25 * (G.edgeSet.ncard : ℝ)^2 := by
  obtain ⟨k,hk,hk',_,h⟩ := cut G hd f
  let m := (G.edgeSet.ncard : ℝ)
  let c := crossing G f
  have hc : 0 ≤ c := by
    have hl : same G f ≤ B G (fun _ => 1) (fun _ => 1) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold A
      split_ifs <;> norm_num
    rw [total] at hl
    unfold c crossing
    linarith
  have hh : (Fintype.card V : ℝ)^2 < 25 * (k*m-k^2*c) := by
    unfold c crossing m
    linarith only [h]
  change 4 * _ * c < 25*m^2
  rcases hc.eq_or_lt with he|he
  · have hm : 0 < m := by
      by_contra! h'
      rw [← he] at hh
      nlinarith [sq_nonneg (Fintype.card V : ℝ)]
    rw [← he, mul_zero]
    positivity
  linarith only [mul_lt_mul_of_pos_right hh he, sq_nonneg (m-2*k*c)]

theorem defect_sharp (hd : Dense G) (f : V → Fin 4) :
    4 * (Fintype.card V : ℝ)^2 * (2 * G.edgeSet.ncard - same G f) <
      75 * (G.edgeSet.ncard : ℝ)^2 := by
  have h := three G f
  have a := max_cut G hd (c₁ ∘ f)
  have b := max_cut G hd (c₂ ∘ f)
  have c := max_cut G hd (c₃ ∘ f)
  unfold crossing at a b c
  linarith only [a,b,c,congrArg (fun x => (Fintype.card V : ℝ)^2 * x) h]

end Sparse
