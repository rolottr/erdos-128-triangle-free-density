import Sparse.Aggregate

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sparse

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Free (s : Set V) : Prop := ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j

def rect (s t : Set V) (x : s) (j : t) := A G x j

def massOf (s : Set V) := (s.ncard : ℝ) / (Fintype.card V : ℝ)

structure Three (s t u : Set V) : Prop where
  fs : Free G s
  ft : Free G t
  fu : Free G u
  st : ∀ i ∈ s, i ∉ t
  su : ∀ i ∈ s, i ∉ u
  tu : ∀ i ∈ t, i ∉ u
  cover : ∀ i, i ∈ s ∨ i ∈ t ∨ i ∈ u

variable {G} {s t u : Set V}

omit [Fintype V] in
lemma unit_rect : UnitMatrix (rect G s t) := by
  intro i j
  unfold rect A
  split <;> norm_num

omit [Fintype V] in
lemma free_nbhd (tri : G.CliqueFree 3) (x : V) : Free G (G.neighborSet x) := by
  intro i hi j hj h
  exact tri {x,i,j} (is3Clique_triple_iff.mpr ⟨hi,hj,h⟩)

lemma below_half (hd : Dense G) (fs : Free G s) : (s.ncard : ℝ) < (Fintype.card V : ℝ)/2 := by
  have zz : B G (ind s) (ind s) = 0 := by
    simpa using independent G s fs (fun _ => 1)
  rw [count] at zz
  have h : 2 * s.ncard + 1 < Fintype.card V := by
    by_contra! h
    have e : (Fintype.card V : ℝ)^2 < 50 * (G.induce s).edgeSet.ncard := by
      exact_mod_cast hd _ h
    nlinarith
  have he : (2:ℝ)*s.ncard+1 < Fintype.card V := by exact_mod_cast h
  linarith

lemma three_sum (h : Three G s t u) (f : V → ℝ) :
    ∑ i, f i = (∑ i : s, f i) + (∑ i : t, f i) + (∑ i : u, f i) := by
  have one (w : Set V) : ∑ i : w, f i = ∑ i, if i ∈ w then f i else 0 := by
    rw [← sum_subtype (univ.filter (· ∈ w)) (by simp : ∀ i, i ∈ univ.filter (· ∈ w) ↔ i ∈ w) f,
      sum_filter]
  rw [one s, one t, one u, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h.cover i with a|a|a
  · simp [a,h.st i a,h.su i a]
  · simp [a,show i ∉ s from fun b => h.st i b a,h.tu i a]
  · simp [a,show i ∉ s from fun b => h.su i b a,show i ∉ t from fun b => h.tu i b a]

lemma size_eq (s : Set V) : (Fintype.card s : ℝ) = s.ncard := by
  simp [Set.ncard_eq_toFinset_card']

lemma partition_mass (h : Three G s t u) (hn : 0 < (Fintype.card V : ℝ)) :
    massOf s + massOf t + massOf u = 1 := by
  have hh := three_sum h (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,size_eq] at hh
  unfold massOf
  rw [← add_div,← add_div,← hh,div_self hn.ne']

lemma degree_in (i : V) (t : Set V) :
    dotAt G (ind t) i = ∑ j : t, A G i j := by
  rw [← sum_subtype (univ.filter (· ∈ t)) (by simp : ∀ j, j ∈ univ.filter (· ∈ t) ↔ j ∈ t) (A G i),
    sum_filter]
  simp [dotAt,ind]

lemma frac_pos [Nonempty V] [Nonempty s] : 0 < massOf s := by
  unfold massOf
  rw [← size_eq]
  positivity

lemma frac_mul [Nonempty V] (s : Set V) :
    (Fintype.card V : ℝ)*massOf s = s.ncard := by
  unfold massOf
  exact mul_div_cancel₀ _ (by positivity)

lemma frac_low [Nonempty V] (hd : Dense G) (fs : Free G s) : massOf s < 1/2 := by
  rw [massOf, div_lt_iff₀ (by positivity)]
  linarith only [below_half hd fs]

lemma pair_density [Nonempty V] [Nonempty s] [Nonempty t]
    (hd : Dense G) (fs : Free G s) (ft : Free G t) (dis : ∀ i ∈ t, i ∉ s)
    (big : 1/2 ≤ massOf s + massOf t) :
    1 < 50*massOf s*(1/2-massOf s)*density (rect G s t) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  let k := (1/2-massOf s)/massOf t
  have kt : k * massOf t = 1/2-massOf s := div_mul_cancel₀ _ frac_pos.ne'
  have hk : k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [frac_low hd fs]) frac_pos.le, (div_le_one frac_pos).mpr (by linarith)⟩
  have ht : 2*((s.ncard : ℝ) + ∑ _ : t, k) = Fintype.card V := by
    rw [sum_const,card_univ,nsmul_eq_mul,size_eq, ← frac_mul t, ← frac_mul s]
    linarith only [congrArg (fun x => (Fintype.card V : ℝ)*x) kt]
  have h := fill G hd t s ft fs dis (fun _ => k) (fun _ _ => hk) ht
  have key : ∑ i : t, k * dotAt G (ind s) i =
      n^2*massOf s*(1/2-massOf s)*density (rect G s t) := by
    rw [← mul_sum, ← B_ind, symB, B_ind]
    have e (i : s) : dotAt G (ind t) i = (t.ncard : ℝ)*E (rect G s t i) := by
      rw [degree_in, ← size_eq, ← E_sum]
      rfl
    simp_rw [e]
    rw [← mul_sum, E_sum (fun i => E (rect G s t i)), size_eq s, ← frac_mul t, ← frac_mul s]
    unfold density n
    rw [← kt]
    ring
  rw [key] at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
  change n^2 < _ at h
  linarith only [h]

lemma around [Nonempty V] [Nonempty t] [Nonempty u] (h : Three G s t u) (x : s) (f : V → ℝ) :
    ∑ j, A G x j * f j = (Fintype.card V : ℝ) *
      (massOf t * E (fun j : t => A G x j * f j) +
       massOf u * E (fun j : u => A G x j * f j)) := by
  rw [three_sum h]
  have hz : ∑ i : s, A G x i * f i = 0 := by
    apply sum_eq_zero
    intro i _
    simp [A,h.fs _ x.property _ i.property]
  rw [hz,zero_add,E_sum (fun j : t => A G x j * f j),
    E_sum (fun j : u => A G x j * f j),size_eq t,size_eq u,← frac_mul t,← frac_mul u]
  ring

lemma root_mass [Nonempty V] [Nonempty t] [Nonempty u] (h : Three G s t u) (x : s) :
    ((G.neighborSet x).ncard : ℝ) = (Fintype.card V : ℝ) *
      mix (massOf t) (massOf u) (rect G s t) (rect G s u) x := by
  have hh := around h x (fun _ => 1)
  simp only [mul_one] at hh
  rw [← mass]
  have hA : ind (G.neighborSet x) = A G x := by
    funext j
    simp [ind,A]
  rw [hA]
  exact hh

lemma root_codeg [Nonempty V] [Nonempty t] [Nonempty u] (h : Three G s t u) (x i : s) :
    dotAt G (ind (G.neighborSet x)) i = (Fintype.card V : ℝ) *
      codeg (massOf t) (massOf u) (rect G s t) (rect G s u) x i := by
  have hA : ind (G.neighborSet x) = A G x := by
    funext j
    simp [ind,A]
  rw [hA]
  unfold dotAt
  simp_rw [mul_comm (A G i _) (A G x _)]
  exact around h x (A G i)

end Sparse
