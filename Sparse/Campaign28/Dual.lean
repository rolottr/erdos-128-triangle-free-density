import Sparse.Campaign28.Dark

/-!
Seven roots are the five vertices of a pentagon and two nonadjacent
vertices missing the pentagon. A score rule expresses either degree,
complement of a directed neighborhood difference, or availability of a common neighbor.
The last two rules use a vertex with a prescribed incidence pattern.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Dual
abbrev J := Fin 7
abbrev Profile := J → Bool
def mask (m : ℕ) (i : J) : Bool := m.testBit i.val
def legal (s : Profile) : Bool :=
  !((s 0 && s 1) || (s 1 && s 2) || (s 2 && s 3) || (s 3 && s 4) || (s 4 && s 0))
def allowed (i j : J) : Bool :=
  !(i.val < 5 && j.val < 5 && ((i.val+1)%5 == j.val || (j.val+1)%5 == i.val))
def apart (m : ℕ) (s : Profile) : Bool :=
  decide (∀ i, mask m i = true → s i = false)

inductive Rule where
  | d (i : J)
  | u (i j : J)
  | a (m : ℕ)
  | b (m : ℕ) (j : J)
open Rule

def budget : Rule → ℕ
  | d _ | a _ => 3
  | u _ _ => 8
  | b _ _ => 8

def value (s : Profile) : Rule → ℕ
  | d i => 10 * (s i).toNat
  | u i j => 10 * (!s i || s j).toNat
  | a m => 10 * (apart m s).toNat
  | b m j => 10 * (!s j || apart m s).toNat

def ok (yes : List ℕ) : Rule → Bool
  | d _ => true
  | u i j => allowed i j
  | a m => decide (m ∈ yes)
  | b m j => decide (m ∈ yes) && !mask m j

def debit : Rule → ℕ
  | d _ | a _ => 1
  | _ => 0
def credit : Rule → ℕ
  | u _ _ | b _ _ => 1
  | _ => 0

def valid (yes no : List ℕ) (r : List Rule) : Prop :=
  r.all (ok yes) = true ∧
  2 * (r.map debit).sum ≤ 3 * (r.map credit).sum ∧ 0 < (r.map credit).sum ∧
  ∀ s : Profile, legal s = true → (∀ m ∈ no, s ≠ mask m) →
    (r.map (value s)).sum ≤ (r.map budget).sum

instance (yes no : List ℕ) (r : List Rule) : Decidable (valid yes no r) := by
  unfold valid
  infer_instance

variable {V : Type} [Fintype V] {G : SimpleGraph V}
def view (G : SimpleGraph V) (f : J → V) (v : V) : Profile :=
  fun i => @decide (G.Adj (f i) v) (Classical.propDecidable _)

omit [Fintype V] in
lemma sees (G : SimpleGraph V) (f : J → V) (v : V) (i : J) :
    view G f v i = true ↔ G.Adj (f i) v := by simp [view]

structure Info (G : SimpleGraph V) : Prop where
  tf : G.CliqueFree 3
  tilt : ∃ t : ℕ, (∀ x, 3 * Fintype.card V ≤ 10 * (G.neighborSet x).ncard + t) ∧
    ∀ x y, ¬ G.Adj x y → 20 * (G.neighborSet x \ G.neighborSet y).ncard + 3*t < 4 * Fintype.card V

def Info.slack (h : Info G) := h.tilt.choose
lemma Info.deg (h : Info G) (x : V) :
    3 * Fintype.card V ≤ 10 * (G.neighborSet x).ncard + h.slack := h.tilt.choose_spec.1 x
lemma Info.tilted (h : Info G) (x y : V) (hn : ¬ G.Adj x y) :
    20 * (G.neighborSet x \ G.neighborSet y).ncard + 3*h.slack < 4 * Fintype.card V :=
  h.tilt.choose_spec.2 x y hn
lemma Info.gap (h : Info G) (x y : V) (hn : ¬ G.Adj x y) :
    5 * (G.neighborSet x \ G.neighborSet y).ncard < Fintype.card V := by
  have := h.tilted x y hn
  omega

lemma Info.of_bound (tf : G.CliqueFree 3)
    (hd : ∀ x, 3 * Fintype.card V < 10 * (G.neighborSet x).ncard)
    (hu : ∀ x y, ¬ G.Adj x y → 5 * (G.neighborSet x \ G.neighborSet y).ncard < Fintype.card V) :
    Info G :=
  ⟨tf,0,fun x => (hd x).le,fun x y hn => by have := hu x y hn; omega⟩

structure Frame (G : SimpleGraph V) (f : J → V) : Prop where
  info : Info G
  good : ∀ v, legal (view G f v) = true
  absent : ∀ i j, allowed i j = true → ¬ G.Adj (f i) (f j)

def Occurs (G : SimpleGraph V) (f : J → V) (m : ℕ) := ∃ x, view G f x = mask m

open scoped Classical
variable {f : J → V} (h : Frame G f)
lemma sum_dec (p : V → Prop) [DecidablePred p] :
    (∑ x, 10 * (decide (p x)).toNat) = 10 * {x | p x}.ncard := by
  have hh (x : V) : (decide (p x)).toNat = if p x then 1 else 0 := by
    by_cases h : p x <;> simp [h]
  simp only [hh, ← mul_sum,sum_boole,Set.ncard_eq_toFinset_card',Nat.cast_id]
  congr 2
  ext
  simp

def flag (G : SimpleGraph V) (x v : V) := decide (G.Adj x v)

include h in
lemma income (x : V) : 3 * Fintype.card V ≤ (∑ v, 10 * (flag G x v).toNat) + h.info.slack := by
  unfold flag
  rw [sum_dec]
  exact h.info.deg x

include h in
lemma outside {x y : V} (hn : ¬G.Adj x y) :
    2 * (8 * Fintype.card V) + (3 * h.info.slack + 1) ≤
      2 * (∑ v, 10 * (!flag G x v || flag G y v).toNat) := by
  have hg (v : V) : (!flag G x v || flag G y v) =
      decide (v ∈ (G.neighborSet x \ G.neighborSet y)ᶜ) := by
    by_cases ha : G.Adj x v <;> by_cases hb : G.Adj y v <;> simp [flag,ha,hb]
  simp_rw [hg]
  have hsum := sum_dec (fun v => v ∈ (G.neighborSet x \ G.neighborSet y)ᶜ)
  simp only [Set.ofPred_mem_eq] at hsum
  rw [hsum]
  have := h.info.tilted x y hn
  have he := Set.ncard_add_ncard_compl (G.neighborSet x \ G.neighborSet y)
  rw [Nat.card_eq_fintype_card] at he
  omega

include h in
lemma avail {x : V} {m : ℕ} (hx : view G f x = mask m) (v : V) (he : G.Adj x v) :
    apart m (view G f v) = true := by
  apply decide_eq_true
  intro i hi
  rw [← hx,sees] at hi
  exact Bool.eq_false_iff.mpr fun hv =>
    G.isIndepSet_neighborSet_of_triangleFree h.info.tf (f i) hi ((sees G f v i).mp hv) he.ne he
include h in
lemma rule_le {yes : List ℕ} (hy : ∀ m ∈ yes, Occurs G f m) (t : Rule) (ht : ok yes t = true) :
    2 * (budget t * Fintype.card V) + credit t * (3 * h.info.slack + 1) ≤
      2 * (∑ v, value (view G f v) t) + debit t * (2 * h.info.slack) := by
  cases t with
  | d i =>
    simp only [budget,credit,debit,zero_mul,one_mul,add_zero]
    have hi : 3 * Fintype.card V ≤ (∑ v, value (view G f v) (d i)) + h.info.slack := income h (f i)
    omega
  | u i j =>
    simp only [budget,credit,debit,zero_mul,one_mul,add_zero]
    exact outside h (h.absent i j ht)
  | a m =>
    obtain ⟨x,hx⟩ := hy m (of_decide_eq_true ht)
    have hh : (∑ v, 10 * (flag G x v).toNat) ≤ ∑ v, value (view G f v) (a m) := by
      apply sum_le_sum
      intro v _
      by_cases he : G.Adj x v
      · simp [value,avail h hx v he,flag,he]
      · simp [flag,he]
    simp only [budget,credit,debit,zero_mul,one_mul,add_zero]
    have := income h x
    omega
  | b m j =>
    simp [ok] at ht
    obtain ⟨x,hx⟩ := hy m ht.1
    have hn : ¬ G.Adj (f j) x := by rw [← sees G f x j,hx,ht.2]; decide
    simp only [budget,credit,debit,zero_mul,one_mul,add_zero]
    refine (outside h hn).trans (Nat.mul_le_mul_left _ (sum_le_sum fun v _ => ?_))
    change 10 * (!view G f v j || flag G x v).toNat ≤ _
    by_cases he : G.Adj x v
    · have h1 : flag G x v = true := by simp [flag,he]
      simp [value,h1,avail h hx v he]
    · have h1 : flag G x v = false := by simp [flag,he]
      simp only [value,h1]
      cases view G f v j <;> cases apart m (view G f v) <;> decide

include h in
lemma add_rules {yes : List ℕ} (hy : ∀ m ∈ yes, Occurs G f m) (r : List Rule)
    (hr : r.all (ok yes) = true) :
    2 * ((r.map budget).sum * Fintype.card V) + (r.map credit).sum * (3 * h.info.slack + 1) ≤
      2 * (∑ v, (r.map (value (view G f v))).sum) + (r.map debit).sum * (2 * h.info.slack) := by
  induction r with
  | nil => simp
  | cons t r ih =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    simp only [List.map_cons,List.sum_cons, Nat.add_mul, sum_add_distrib]
    have := rule_le h hy t hr.1
    have := ih hr.2
    omega

include h in
theorem reject (yes no : List ℕ) (i : J) (r : List Rule)
    (hv : valid yes no (d i :: r))
    (hy : ∀ m ∈ yes, Occurs G f m) (hn : ∀ m ∈ no, ¬Occurs G f m) : False := by
  let l := d i :: r
  have hh : (∑ v, (l.map (value (view G f v))).sum) ≤ (l.map budget).sum * Fintype.card V := by
    have hh := sum_le_sum (s := univ) (fun v _ => hv.2.2.2 _ (h.good v)
      (fun m hm he => hn m hm ⟨v,he⟩))
    rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at hh
    exact hh
  have hr := add_rules h hy l hv.1
  have hc : (l.map debit).sum * (2 * h.info.slack) < (l.map credit).sum * (3 * h.info.slack + 1) := by
    have h₁ : 2 * (l.map debit).sum ≤ 3 * (l.map credit).sum := hv.2.1
    have h₂ : 0 < (l.map credit).sum := hv.2.2.1
    linarith only [Nat.mul_le_mul_right h.info.slack h₁, h₂]
  omega

end SparseHalf.Dual
