import Sparse.Campaign28.Dark
import Sparse.Campaign28.Independent

/-!
A finite nonnegative combination of Case B constraints singles out each
Clebsch class. All certificate entries are checked by kernel reduction.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Dark
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (h : G.CliqueFree 3) (Q : Copy G)

omit [Fintype V] in
include h in
lemma Copy.exact_link (i j : Site) : G.Adj (Q.f i) (Q.f j) ↔ link i j = true := by
  refine ⟨fun he => ?_, Q.edges i j⟩
  by_contra hn
  obtain ⟨k,hi,hj⟩ := two_step i j (Bool.eq_false_iff.mpr hn)
  exact G.isIndepSet_neighborSet_of_triangleFree h (Q.f k)
    (Q.edges i k hi).symm (Q.edges j k hj).symm he.ne he

omit [Fintype V] in
include h in
lemma Copy.inj : Function.Injective Q.f := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk⟩ := separate i j hn
  apply hk
  apply Bool.eq_iff_iff.mpr
  rw [← Q.exact_link h, ← Q.exact_link h, he]

abbrev Row := ℕ × Site × Site

def rows : List Row :=
  [(3,0,3),(3,0,5),(3,0,6),(3,0,7),(3,0,9),
   (3,0,10),(3,0,11),(3,0,12),(3,0,13),(3,0,14),
   (7,1,6),(7,1,7),(7,1,10),(7,1,11),(7,1,12),
   (7,1,13),(7,2,5),(7,2,7),(7,2,9),(7,2,11),
   (7,2,12),(7,2,14),(7,3,4),(7,3,8),(7,3,15),
   (7,4,7),(7,4,9),(7,4,10),(7,4,13),(7,4,14),
   (7,5,8),(7,5,15),(7,6,8),(7,6,15),(7,8,11),
   (7,8,13),(7,8,14),(7,9,15),(7,10,15),(7,12,15)]

def hit (a b s : Site) := (link a s || link b s).toNat
def score (f : Site → Site → Site → ℕ) (l : List Row) (s : Site) : ℕ :=
  (l.map fun r => r.1 * f r.2.1 r.2.2 s).sum
def check (r : Row) : Bool := r.2.1 != r.2.2 && !link r.2.1 r.2.2

lemma row_ok : rows.all check = true := by decide
lemma row_mass : (rows.map Prod.fst).sum = 240 := by decide
set_option maxHeartbeats 2000000 in
lemma row_score : ∀ s, score hit rows s = 114 + 96 * (if s = 0 then 1 else 0) := by decide

lemma shift (i j k : Site) : link (plus i j) k = link j (plus i k) := by
  rw [← translate i j (plus i k), cancel]

lemma plus_zero : ∀ i j, plus i j = 0 ↔ j = i := by decide

lemma score_sum (f : Site → Site → Site → ℕ) (c : V → Site) (d : ℕ)
    (hu : ∀ a b, a ≠ b → link a b = false →
      (∑ x, 26 * f a b (c x)) ≤ d)
    (l : List Row) (hl : l.all check = true) :
    (∑ x, 26 * score f l (c x)) ≤ (l.map Prod.fst).sum * d := by
  induction l with
  | nil => simp [score]
  | cons r l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    have hr := hl.1
    simp [check] at hr
    simp only [score, List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib,
      Nat.add_mul]
    refine Nat.add_le_add ?_ (ih hl.2)
    have h₀ := Nat.mul_le_mul_left r.1 (hu _ _ hr.1 hr.2)
    rw [mul_sum] at h₀
    simpa only [Nat.mul_left_comm 26 r.1] using h₀

def cell (c : V → Site) (i : Site) := {x | c x = i}

lemma size_sum (p : V → Prop) [DecidablePred p] :
    (∑ x, if p x then 1 else 0 : ℕ) = {x | p x}.ncard := by
  rw [sum_boole, Set.ncard_eq_toFinset_card', Nat.cast_id]
  apply congrArg Finset.card
  ext
  simp

def Capped (G : SimpleGraph V) : Prop := ∀ x y, x ≠ y → ¬G.Adj x y →
  wt (fun v => G.Adj x v ∨ G.Adj y v) ≤ 13 * Fintype.card V

variable (cap : Capped G)

include h Q in
lemma Copy.observation (c : V → Site) (hc : ∀ x, G.Adj x = G.Adj (Q.f (c x))) (i : Site)
    (f : Site → Site → Site → ℕ) (P : Prop → Prop → Prop) (d : ℕ)
    (hf : ∀ a b t, f a b t = bit (P (link a t = true) (link b t = true)))
    (lim : ∀ x y, x ≠ y → ¬G.Adj x y → wt (fun v => P (G.Adj x v) (G.Adj y v)) ≤ d)
    (a b : Site) (hab : a ≠ b) (hn : link a b = false) :
    (∑ x, 26 * f a b (plus i (c x))) ≤ d := by
  have hne : Q.f (plus i a) ≠ Q.f (plus i b) := by
    intro he
    have hh := congrArg (plus i) (Q.inj h he)
    rw [cancel,cancel] at hh
    exact hab hh
  have hno : ¬ G.Adj (Q.f (plus i a)) (Q.f (plus i b)) := by
    rw [Q.exact_link h, translate, hn]
    decide
  refine le_trans (le_of_eq ?_) (lim _ _ hne hno)
  unfold wt
  refine sum_congr rfl fun x _ => ?_
  have rel (j : Site) : G.Adj (Q.f (plus i j)) x ↔ link j (plus i (c x)) = true := by
    rw [G.adj_comm, hc x, G.adj_comm, Q.exact_link h, shift]
  simp only [hf, rel]

include h Q cap in
lemma Copy.bound (c : V → Site) (hc : ∀ x, G.Adj x = G.Adj (Q.f (c x))) (i : Site) :
    16 * (cell c i).ncard ≤ Fintype.card V := by
  have hu := Q.observation h c hc i hit Or _ (by
    intro a b t
    unfold hit bit
    cases link a t <;> cases link b t <;> simp) cap
  have hb := score_sum hit (fun x => plus i (c x)) _ hu rows row_ok
  simp only [row_score, plus_zero, row_mass, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul] at hb
  unfold cell
  rw [← size_sum]
  omega

lemma sum_sites (c : V → Site) (f : Site → ℕ) :
    (∑ i, f i * (cell c i).ncard) = ∑ x, f (c x) := by
  unfold cell
  simp_rw [← size_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [mul_ite]

include h Q cap in
lemma Copy.balanced (c : V → Site) (hc : ∀ x, G.Adj x = G.Adj (Q.f (c x))) (i : Site) :
    16 * (cell c i).ncard = Fintype.card V := by
  have h₀ : (∑ j, 16 * (cell c j).ncard) = ∑ _ : Site, Fintype.card V := by
    rw [sum_sites c (fun _ => 16)]
    simp [Site, Nat.mul_comm]
  exact (sum_eq_sum_iff_of_le (fun j _ => Q.bound h cap c hc j)).mp h₀ i (mem_univ i)

def keep (s : Site) : Bool :=
  match s.val with
  | 0 | 3 | 5 | 6 | 8 | 11 | 13 | 14 => true
  | _ => false

lemma kept : ∀ i j, keep i = true → keep j = true → link i j = true → j = plus 8 i :=
  by decide

lemma eight : (∑ i, (keep i).toNat) = 8 := by decide

def Sharp (G : SimpleGraph V) : Prop :=
  ∃ s : Set V, 2 * s.ncard ≥ Fintype.card V ∧ 64 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2

include h Q cap in
theorem Copy.half_of_cover (hd : ∀ x, ∃ i, G.Adj x = G.Adj (Q.f i)) : Sharp G := by
  choose c hc using hd
  let s := {x | keep (c x) = true}
  have hs : 2 * s.ncard = Fintype.card V := by
    have hc₀ : s.ncard = ∑ i, (keep i).toNat * (cell c i).ncard := by
      rw [sum_sites c (fun i => (keep i).toNat)]
      unfold s
      rw [← size_sum]
      apply sum_congr rfl
      intro i _
      cases keep (c i) <;> simp
    have eq : 16 * s.ncard = 8 * Fintype.card V := by
      rw [hc₀, mul_sum, ← eight, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Nat.mul_left_comm, Q.balanced h cap c hc]
    omega
  have hd : ∀ x ∈ s, deg G (mark s) x ≤ (Fintype.card V : ℝ) / 16 := by
    intro x hx
    rw [mark_deg, mass_mark, le_div_iff₀ (by norm_num), mul_comm]
    have hsub : G.neighborSet x ∩ s ⊆ cell c (plus 8 (c x)) := by
      intro y hy
      have he : G.Adj x y := hy.1
      rw [hc x, G.adj_comm, hc y, G.adj_comm, Q.exact_link h] at he
      exact kept _ _ hx hy.2 he
    have := (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard hsub)).trans_eq (Q.balanced h cap c hc _)
    exact_mod_cast this
  have hf := form_bound G s (mark s) _ hd
  rw [mark_form, mass_mark] at hf
  have hs' : 2 * (s.ncard : ℝ) = Fintype.card V := by exact_mod_cast hs
  refine ⟨s, hs.ge, ?_⟩
  have hh : 64 * ((G.induce s).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    rw [← hs'] at hf ⊢
    linarith
  exact_mod_cast hh

variable (r : Regime G)
include r Q cap in
theorem Copy.half : Sharp G := Q.half_of_cover r.tf cap (Q.complete r)

lemma sharp_of_indep (s : Set V) (hs : G.IsIndepSet s)
    (hl : 2 * s.ncard ≥ Fintype.card V) : Sharp G := by
  refine ⟨s,hl,?_⟩
  have h₀ := zero_form G s hs
  rw [mark_form] at h₀
  have he : ((G.induce s).edgeSet.ncard : ℝ) = 0 := by linarith
  have : (G.induce s).edgeSet.ncard = 0 := by exact_mod_cast he
  simp [this]

include h in
lemma bipartite (hc : ∀ x y, ¬ G.Adj x y → 0 < cn G x y) (hn : ¬ Nonempty (Cycle G)) : Sharp G := by
  cases isEmpty_or_nonempty V with
  | inl he =>
    exact sharp_of_indep ∅ (by intro a ha; contradiction) (by simp)
  | inr ne =>
    obtain ⟨x⟩ := ne
    let s := G.neighborSet x
    have hi : G.IsIndepSet sᶜ := by
      intro y hy z hz _ hyz
      obtain ⟨a,hxa, hya⟩ := wt_pos (hc x y hy)
      obtain ⟨b,hxb, hzb⟩ := wt_pos (hc x z hz)
      apply hn
      refine ⟨⟨![x,a,y,z,b],?_⟩⟩
      intro i
      fin_cases i
      · exact hxa
      · exact hya.symm
      · exact hyz
      · exact hzb
      · exact hxb.symm
    have hh := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card] at hh
    by_cases hl : 2 * s.ncard ≥ Fintype.card V
    · exact sharp_of_indep s (G.isIndepSet_neighborSet_of_triangleFree h x) hl
    · exact sharp_of_indep sᶜ hi (by omega)

include r in
lemma no_cycle (hn : ¬ Nonempty (Cycle G)) : Sharp G :=
  bipartite r.tf (fun x y hn => lt_of_le_of_lt (Nat.zero_le _) (common r x y hn).1) hn

theorem caseB_minimum_degree (tf : G.CliqueFree 3)
    (cap : ∀ x y, x ≠ y → ¬G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V)
    (mind : ∀ x, 4 * Fintype.card V < 13 * (G.neighborSet x).ncard) :
    ∃ s : Set V, 2 * s.ncard ≥ Fintype.card V ∧
      64 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hc : Capped G := by
    intro x y hxy hn
    rw [wt_card]
    change 26 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ 13 * Fintype.card V
    have := cap x y hxy hn
    omega
  have hm : ∀ x, 8 * Fintype.card V < wt (G.Adj x) := by
    intro x
    rw [wt_card]
    change 8 * Fintype.card V < 26 * (G.neighborSet x).ncard
    have := mind x
    omega
  have h : Regime G := by
    refine ⟨tf,hm,fun x y hxy hn => ?_⟩
    have := hc x y hxy hn
    have := hm x
    omega
  by_cases hn : Nonempty (Cycle G)
  · obtain ⟨Q⟩ := extract h hn.some
    exact Q.half hc h
  · exact no_cycle h hn

end SparseHalf.Dark
