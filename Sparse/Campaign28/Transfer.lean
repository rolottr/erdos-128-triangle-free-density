import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
Real-weight pair transfers and exact replication for sparse halves.
For prior rational rounding see Wiseman (PALOMAR-2026-12-04-000057),
Voskresenskii (PALOMAR-2026-12-22-000132), and the balanced blowup
observation in google-deepmind/formal-conjectures PR 11084.
The ordered edge normalization follows the degree-sum identity as in
chelindos-eng, open-math-agents PR 401030, and iskamag's reduction R2.
-/

open SimpleGraph Finset
noncomputable section
namespace SparseHalf
variable {V : Type} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
def adj (i j : V) : ℝ := if G.Adj i j then 1 else 0

def deg (x : V → ℝ) (i : V) : ℝ := ∑ j, adj G i j * x j

def form (x y : V → ℝ) : ℝ := ∑ i, x i * deg G y i

theorem form_eq (x y : V → ℝ) :
    form G x y = ∑ i, ∑ j, adj G i j * (x i * y j) := by
  simp only [form, deg, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem form_swap (x y : V → ℝ) : form G x y = form G y x := by
  rw [form_eq, form_eq, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show adj G j i = adj G i j by
        by_cases h : G.Adj j i
        · simp [adj, h, h.symm]
        · simp [adj, h, mt Adj.symm h], mul_comm (x j)]

theorem form_mono {x y : V → ℝ} (h : ∀ i, 0 ≤ x i) (hle : ∀ i, x i ≤ y i) :
    form G x x ≤ form G y y := by
  rw [form_eq, form_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul (hle i) (hle j) (h j) ((h i).trans (hle i))) ?_
  unfold adj
  split <;> norm_num

open scoped Classical in
def shift (x : V → ℝ) (a b : V) (t : ℝ) (i : V) :=
  x i + (if i = a then t else 0) - (if i = b then t else 0)

lemma shift_sum (x : V → ℝ) (a b : V) (t : ℝ) :
    ∑ i, shift x a b t i = ∑ i, x i := by
  classical
  simp [shift, sum_sub_distrib, sum_add_distrib]

lemma shift_form (x y : V → ℝ) (a b : V) (t : ℝ) :
    form G (shift x a b t) y = form G x y + t * (deg G y a - deg G y b) := by
  classical
  simp [form, shift, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]
  ring

lemma shift_deg (x : V → ℝ) (a b : V) (t : ℝ) (i : V) :
    deg G (shift x a b t) i = deg G x i + adj G i a * t - adj G i b * t := by
  classical
  simp [deg, shift, mul_sub, mul_add, mul_ite, sum_sub_distrib, sum_add_distrib]

lemma shift_cost (x : V → ℝ) (a b : V) (t : ℝ) (ht : 0 ≤ t)
    (hd : deg G x a ≤ deg G x b) :
    form G (shift x a b t) (shift x a b t) ≤ form G x x := by
  rw [shift_form, form_swap, shift_form, shift_deg, shift_deg]
  have h : ∀ i j, 0 ≤ adj G i j := by
    intro i j
    unfold adj
    split <;> norm_num
  have hz : ∀ i, adj G i i = 0 := by simp [adj]
  rw [hz, hz]
  apply add_le_of_le_of_nonpos
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hd))
  · exact mul_nonpos_of_nonneg_of_nonpos ht (by
      linarith [mul_nonneg (h a b) ht, mul_nonneg (h b a) ht])

def frac (x : V → ℝ) : Finset V := univ.filter fun i => 0 < x i ∧ x i < 1

lemma move (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (a b : V) (ha : a ∈ frac x) (hb : b ∈ frac x) (hne : a ≠ b)
    (hd : deg G x a ≤ deg G x b) :
    ∃ y : V → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, y i) = ∑ i, x i ∧
      form G y y ≤ form G x x ∧ (frac y).card < (frac x).card := by
  classical
  let t := min (1 - x a) (x b)
  have ht : 0 ≤ t := le_min (sub_nonneg.mpr (hx a).2) (hx b).1
  have ta : t ≤ 1 - x a := min_le_left _ _
  have tb : t ≤ x b := min_le_right _ _
  let y := shift x a b t
  have ya : y a = x a + t := by simp [y, shift, hne]
  have yb : y b = x b - t := by simp [y, shift, hne.symm]
  have yc : ∀ i, i ≠ a → i ≠ b → y i = x i := by
    intros i hi hj
    simp [y, shift, hi, hj]
  refine ⟨y, ?_, shift_sum .., shift_cost G x a b t ht hd, card_lt_card ⟨?_, ?_⟩⟩
  · intro i
    by_cases h : i = a
    · rw [h, ya, Set.mem_Icc]
      constructor <;> linarith [(hx a).1]
    by_cases g : i = b
    · rw [g, yb, Set.mem_Icc]
      constructor <;> linarith [(hx b).2]
    rw [yc i h g]
    exact hx i
  · intro i hi
    by_cases h : i = a
    · exact h.symm ▸ ha
    by_cases g : i = b
    · exact g.symm ▸ hb
    simp only [frac, mem_filter, yc i h g] at hi ⊢
    exact hi
  · intro h
    have hu := (mem_filter.mp (h ha)).2.2
    have hv := (mem_filter.mp (h hb)).2.1
    rw [ya] at hu
    rw [yb] at hv
    rcases min_choice (1 - x a) (x b) with h' | h' <;> change t = _ at h' <;> linarith

open scoped Classical in
def mark (s : Set V) (i : V) : ℝ := if i ∈ s then 1 else 0

lemma mark_sum (s : Set V) : ∑ i, mark s i = (s.ncard : ℝ) := by
  classical
  rw [Set.ncard_eq_toFinset_card s, show s.toFinite.toFinset = univ.filter (· ∈ s) by
    ext; simp]
  simp [mark, sum_boole]

lemma mark_form (s : Set V) :
    form G (mark s) (mark s) = 2 * ((G.induce s).edgeSet.ncard : ℝ) := by
  classical
  let S := s.toFinite.toFinset
  have sm : ∀ i, mark s i = if i ∈ S then 1 else 0 := by simp [S, mark]
  simp only [form, deg, sm, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    ← sum_filter, show univ.filter (· ∈ S) = S by ext; simp]
  have hh : (G.induce s).edgeSet.ncard = (G.induce s).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hh, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_sum]
  have hS : ∀ i, i ∈ S ↔ i ∈ s := by simp [S]
  rw [Finset.sum_subtype S hS (fun i => ∑ j ∈ S, adj G i j)]
  apply sum_congr rfl
  intro i _
  simp only [adj, sum_boole]
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨(hS _).mpr w.2, by simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] using hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    exact ⟨⟨w, (hS _).mp (mem_filter.mp hw).1⟩, by
      simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] using (mem_filter.mp hw).2, rfl⟩

lemma almost_integral (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y : V → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, y i) = ∑ i, x i ∧
      form G y y ≤ form G x x ∧ (frac y).card ≤ 1 := by
  classical
  let P (n : ℕ) := ∃ y : V → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ i, y i) = ∑ i, x i ∧ form G y y ≤ form G x x ∧ (frac y).card = n
  have hp : ∃ n, P n := ⟨_, x, hx, rfl, le_rfl, rfl⟩
  obtain ⟨y, hy, hs, hc, hf⟩ := Nat.find_spec hp
  refine ⟨y, hy, hs, hc, ?_⟩
  by_contra! h
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
  have H := (le_total (deg G y a) (deg G y b)).elim
    (move G y hy a b ha hb hab) (move G y hy b a hb ha hab.symm)
  obtain ⟨z, hz, hzs, hzc, hzf⟩ := H
  exact (not_lt_of_ge (Nat.find_min' hp (m := (frac z).card)
    ⟨z, hz, hzs.trans hs, hzc.trans hc, rfl⟩)) (hzf.trans_eq hf)

/-- Real weights of mass at least an integer m can be rounded to an induced
subgraph with at least m vertices, charging at most the initial quadratic cost. -/
theorem round_down (x : V → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (m : ℕ)
    (hm : (m : ℝ) ≤ ∑ i, x i) :
    ∃ s : Set V, m ≤ s.ncard ∧
      2 * ((G.induce s).edgeSet.ncard : ℝ) ≤ form G x x := by
  classical
  obtain ⟨y, hy, hs, hc, hf⟩ := almost_integral G x hx
  let s := {i | y i = 1}
  have hle : ∀ i, mark s i ≤ y i := by
    intro i
    by_cases h : y i = 1
    · simp [mark, s, h]
    · simpa [mark, s, h] using (hy i).1
  refine ⟨s, ?_, ?_⟩
  · have hsmall : ∑ i ∈ frac y, y i < 1 := by
      rcases (frac y).eq_empty_or_nonempty with h | ⟨a, ha⟩
      · simp [h]
      have h : frac y = {a} := by
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => card_le_one.mp hf i hi a ha, fun h => h.symm ▸ ha⟩
      rw [h, sum_singleton]
      exact (mem_filter.mp ha).2.2
    have splitY : (∑ i, y i) = (s.ncard : ℝ) + ∑ i ∈ frac y, y i := by
      rw [← mark_sum, frac, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases (hy i).2.eq_or_lt with he | hl
      · simp [mark, s, he]
      rcases (hy i).1.eq_or_lt with he | hp
      · simp [mark, s, ← he]
      simp [mark, s, hp, hl, hl.ne]
    have hlt : (m : ℝ) < (s.ncard : ℝ) + 1 := by linarith
    have hnat : m < s.ncard + 1 := by exact_mod_cast hlt
    omega
  · rw [← mark_form]
    exact (form_mono G (fun i => by unfold mark; split <;> norm_num) hle).trans hc

/-- Replicating each vertex by an independent fibre adds no diagonal terms. -/
lemma replication {k : ℕ} (x : V × Fin k → ℝ) :
    form (G.comap Prod.fst) x x =
      form G (fun i => ∑ j, x (i, j)) (fun i => ∑ j, x (i, j)) := by
  have ha (i j : V) (a b : Fin k) : adj (G.comap Prod.fst) (i,a) (j,b) = adj G i j := by
    rfl
  simp only [form, deg, Fintype.sum_prod_type, ha, ← mul_sum, ← sum_mul]

omit [Fintype V] in
lemma triangle_replication (k : ℕ) (h : G.CliqueFree 3) :
    (G.comap (Prod.fst : V × Fin k → V)).CliqueFree 3 := by
  classical
  intro s hs
  apply h (s.image Prod.fst)
  constructor
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    exact hs.1 ha hb (fun he => hij (congrArg Prod.fst he))
  · rw [card_image_of_injOn, hs.2]
    intro a ha b hb he
    by_contra hn
    have hab : G.Adj a.1 b.1 := hs.1 ha hb hn
    exact hab.ne he

lemma form_scale (x : V → ℝ) (c : ℝ) :
    form G (fun i => c * x i) (fun i => c * x i) = c ^ 2 * form G x x := by
  simp only [form_eq, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Descend any subset of a k-fold blowup carrying at least k times m vertices. -/
theorem descend (k m : ℕ) (hk : 0 < k) (s : Set (V × Fin k)) (hs : k * m ≤ s.ncard) :
    ∃ t : Set V, m ≤ t.ncard ∧
      k ^ 2 * (G.induce t).edgeSet.ncard ≤ ((G.comap Prod.fst).induce s).edgeSet.ncard := by
  classical
  let c : ℝ := k
  have hc : 0 < c := by unfold c; exact_mod_cast hk
  let x (i : V) := ∑ j : Fin k, mark s (i, j)
  let y (i : V) := x i / c
  have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨div_nonneg (sum_nonneg fun j _ => ?_) hc.le, (div_le_iff₀ hc).mpr ?_⟩
    · unfold mark
      split <;> norm_num
    · have h : x i ≤ ∑ _j : Fin k, (1 : ℝ) :=
        sum_le_sum fun j _ => by unfold mark; split <;> norm_num
      simpa [c] using h
  have hm : (m : ℝ) ≤ ∑ i, y i := by
    have H := mark_sum s
    rw [Fintype.sum_prod_type] at H
    unfold y x
    rw [← sum_div, H, le_div_iff₀ hc, mul_comm]
    unfold c
    exact_mod_cast hs
  obtain ⟨t, ht, h⟩ := round_down G y hy m hm
  refine ⟨t, ht, ?_⟩
  have e : 2 * (((G.comap Prod.fst).induce s).edgeSet.ncard : ℝ) = c ^ 2 * form G y y := by
    rw [← mark_form, replication, ← form_scale]
    have he : (fun i => c * y i) = x := funext fun i => mul_div_cancel₀ _ hc.ne'
    rw [he]
  have hu := mul_le_mul_of_nonneg_left h (sq_nonneg c)
  have he : c ^ 2 * ((G.induce t).edgeSet.ncard : ℝ) ≤
      (((G.comap Prod.fst).induce s).edgeSet.ncard : ℝ) := by linarith
  unfold c at he
  exact_mod_cast he

/-- Upper bounds are only required for large even orders, with arbitrary positive slack. -/
def Asymptotic (A B : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → Even (Fintype.card V) → G.CliqueFree 3 →
    ∃ s : Set V, Fintype.card V / 2 ≤ s.ncard ∧
      (A : ℝ) * (G.induce s).edgeSet.ncard ≤ (B + ε) * (Fintype.card V : ℝ) ^ 2

/-- Integer strictness gives a gap of at least one, independent of the replication factor. -/
theorem amplify (A B : ℕ) (hd : ∀ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V →
    A * (G.induce s).edgeSet.ncard > B * Fintype.card V ^ 2)
    (k : ℕ) (hk : 0 < k) (s : Set (V × Fin k)) (hs : Fintype.card (V × Fin k) / 2 ≤ s.ncard) :
    k ^ 2 * (B * Fintype.card V ^ 2 + 1) ≤
      A * ((G.comap Prod.fst).induce s).edgeSet.ncard := by
  have hm : k * (Fintype.card V / 2) ≤ s.ncard := by
    refine le_trans ?_ hs
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card V)]
    exact Nat.mul_div_le_mul_div_assoc _ _ _
  obtain ⟨t, ht, he⟩ := descend G k _ hk s hm
  have h := hd t (by omega)
  calc
    _ ≤ k ^ 2 * (A * (G.induce t).edgeSet.ncard) := Nat.mul_le_mul_left _ h
    _ = A * (k ^ 2 * (G.induce t).edgeSet.ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

theorem transfer (A B : ℕ) (has : Asymptotic A B) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hd : ∀ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V →
      A * (G.induce s).edgeSet.ncard > B * Fintype.card V ^ 2) : ¬ G.CliqueFree 3 := by
  intro ht
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have he := hd ∅ (by omega)
    have hz := mark_form G (∅ : Set V)
    simp [form, mark] at hz
    simp [hz] at he
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by unfold n; positivity
  obtain ⟨N, hN⟩ := has (1 / (2 * n ^ 2)) (by positivity)
  let k := 2 * (N + 1)
  have hk : 0 < k := by unfold k; omega
  have hsize : N ≤ Fintype.card (V × Fin k) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (show N ≤ k by unfold k; omega).trans (Nat.le_mul_of_pos_left _ hn)
  have heven : Even (Fintype.card (V × Fin k)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (even_two.mul_right (N + 1)).mul_left _
  obtain ⟨s, hs, hu⟩ := hN _ _ hsize heven (triangle_replication G k ht)
  have hl := amplify G A B hd k hk s hs
  have hl' : (k : ℝ) ^ 2 * (B * n ^ 2 + 1) ≤
      (A : ℝ) * ((G.comap Prod.fst).induce s).edgeSet.ncard := by
    unfold n
    exact_mod_cast hl
  have h := hl'.trans hu
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul (Fintype.card V) k] at h
  change _ ≤ ((B : ℝ) + 1 / (2 * n ^ 2)) * (n * k) ^ 2 at h
  have he : ((B : ℝ) + 1 / (2 * n ^ 2)) * (n * k) ^ 2 =
      (k : ℝ) ^ 2 * (B * n ^ 2 + 1 / 2) := by field_simp
  rw [he] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (by linarith) (by positivity))

/-- The conclusion is the main declaration from FormalConjectures/ErdosProblems/128.lean
at blob 9e817362ddfe93460285feaa134c09257b4d5dc6. The premise remains open. -/
theorem erdos_128_of_asymptotic (h : Asymptotic 50 1) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  simpa only [one_mul] using transfer 50 1 h

end SparseHalf
