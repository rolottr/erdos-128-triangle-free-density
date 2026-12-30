import Sparse.Campaign28.Transfer

/-!
A relaxation of Case B from OMA PR 401030 (chelindos-eng) allowing
nonedge neighborhood unions larger than half the order. The cardinality convention
in this module multiplies each count by 26, so the common-neighbor
threshold is 3n when every degree exceeds 4n/13.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Dark
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

abbrev I := Fin 5
def bit (p : Prop) : ℕ := if p then 1 else 0
def wt (p : V → Prop) : ℕ := ∑ x, 26 * bit (p x)

lemma wt_card (p : V → Prop) : wt p = 26 * {x | p x}.ncard := by
  classical
  unfold wt bit
  rw [← mul_sum, sum_boole, Set.ncard_eq_toFinset_card']
  apply congrArg (26 * ·)
  apply congrArg Finset.card
  ext
  simp

lemma wt_pos {p : V → Prop} (hp : 0 < wt p) : ∃ v, p v := by
  by_contra! h
  simp [wt, bit, h] at hp

lemma wt_union (p q : V → Prop) :
    wt p + wt q = wt (fun v => p v ∨ q v) + wt (fun v => p v ∧ q v) := by
  simp only [wt, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases a : p v <;> by_cases b : q v <;> simp [bit,a,b]

lemma wt_mono {p q : V → Prop} (h : ∀ i, p i → q i) : wt p ≤ wt q := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : p i
  · simp [bit,hi,h i hi]
  · simp [bit,hi]

abbrev N (G : SimpleGraph V) (x : V) := G.Adj x
abbrev cn (G : SimpleGraph V) (x y : V) := wt fun v => G.Adj x v ∧ G.Adj y v

structure Regime (G : SimpleGraph V) : Prop where
  tf : G.CliqueFree 3
  mind : ∀ v, 8 * Fintype.card V < wt (G.Adj v)
  gap : ∀ x y, x ≠ y → ¬G.Adj x y →
    wt (fun v => G.Adj x v ∨ G.Adj y v) < wt (G.Adj x) + 5 * Fintype.card V

variable (h : Regime G)
include h in
lemma common (x y : V) (hne : ¬G.Adj x y) :
    3 * Fintype.card V < cn G x y ∧
    wt (G.Adj x) < cn G x y + 5 * Fintype.card V := by
  unfold cn
  by_cases he : x = y
  · subst y
    simp only [and_self]
    change 3 * Fintype.card V < wt (G.Adj x) ∧ wt (G.Adj x) < wt (G.Adj x) + 5 * Fintype.card V
    have := Fintype.card_pos_iff.mpr (Nonempty.intro x)
    constructor <;> have := h.mind x <;> omega
  have := wt_union (G.Adj x) (G.Adj y)
  have := h.gap x y he hne
  have hyx := h.gap y x (Ne.symm he) (mt Adj.symm hne)
  rw [show (fun v => G.Adj y v ∨ G.Adj x v) = (fun v => G.Adj x v ∨ G.Adj y v) by
        funext v; exact propext or_comm] at hyx
  have := h.mind x
  have := h.mind y
  constructor <;> omega

include h in
lemma noTri {x y z : V} (hx : G.Adj x z) (hy : G.Adj y z) : ¬G.Adj x y :=
  fun he => G.isIndepSet_neighborSet_of_triangleFree h.tf z hx.symm hy.symm he.ne he

structure Cycle (G : SimpleGraph V) where
  v : I → V
  edges : ∀ i, G.Adj (v i) (v (i+1))

namespace Cycle
variable (C : Cycle G)

def sees (x : V) (i : I) := G.Adj (C.v i) x
def dark (x : V) := ∀ i, ¬C.sees x i
def pair (x : V) (i : I) := C.sees x (i+4) ∧ C.sees x (i+1)
def spill (x : V) := ∀ i, ¬C.pair x i
def Y (z : V) (i : I) (x : V) := G.Adj z x ∧ C.pair x i
def B (z : V) (x : V) := G.Adj z x ∧ C.spill x
def Z (z : V) (x : V) := G.Adj z x ∧ C.dark x

lemma turn (i : I) : i + 4 + 1 = i := by revert i; decide
include h in
lemma apart (i : I) : ¬G.Adj (C.v i) (C.v (i+2)) := by
  apply noTri h (C.edges i)
  have he : i + 2 = i + 1 + 1 := by revert i; decide
  rw [he]
  exact (C.edges (i+1)).symm

include h in
lemma distinct (i : I) : C.v i ≠ C.v (i+2) := by
  intro he
  have he' : (i+2)+2 = i+4 := by clear he; revert i; decide
  have ht := C.apart h (i+2)
  rw [he', ← he] at ht
  exact ht (by simpa only [turn] using (C.edges (i+4)).symm)

def legal (s : I → Bool) := ∀ i, (s i && s (i+1)) = false

def two (s : I → Bool) (i : I) := s (i+4) && s (i+1)
def b (a : Bool) : ℕ := if a then 1 else 0
def pattern (x : V) (i : I) := decide (C.sees x i)

include h in
lemma legal_pattern (x : V) : legal (C.pattern x) := by
  intro i
  have hl : C.sees x i → ¬C.sees x (i+1) := fun hi hj => noTri h hi hj (C.edges i)
  simpa [pattern]

set_option maxHeartbeats 1500000 in
lemma dark_bool : ∀ s : I → Bool, (∀ i, (s i && s (i+1)) = false) →
    1 + (∑ i, b (s i)) ≤ (if ∀ i, s i = false then 1 else 0) +
      ∑ i, b (s i || s (i+2)) := by decide

set_option maxHeartbeats 1500000 in
lemma spill_bool : ∀ s : I → Bool, (∀ i, (s i && s (i+1)) = false) →
    (∑ i, b (s i)) + (if ∀ i, two s i = false then 1 else 0) +
      (if ∀ i, s i = false then 1 else 0) ≤ 2 := by decide

omit [Fintype V] in
lemma bit_pattern (x : V) (i : I) : b (C.pattern x i) = bit (G.Adj (C.v i) x) := by
  by_cases h : G.Adj (C.v i) x <;> simp [b, pattern, bit, sees, h]

omit [Fintype V] in
lemma bit_dark (x : V) : (if ∀ i, C.pattern x i = false then 1 else 0) = bit (C.dark x) := by
  have he : (∀ i, C.pattern x i = false) ↔ C.dark x := by simp [pattern,dark]
  by_cases hx : C.dark x
  · simp [bit,hx,he.mpr hx]
  · simp [bit,hx,mt he.mp hx]

omit [Fintype V] in
lemma bit_spill (x : V) : (if ∀ i, two (C.pattern x) i = false then 1 else 0) =
    bit (C.spill x) := by
  simp [two,pattern,bit,spill,pair]

omit [Fintype V] in
lemma bit_union (x : V) (i : I) : b (C.pattern x i || C.pattern x (i+2)) =
    bit (G.Adj (C.v i) x ∨ G.Adj (C.v (i+2)) x) := by
  by_cases h : G.Adj (C.v i) x <;> by_cases k : G.Adj (C.v (i+2)) x <;>
    simp [b,pattern,bit,sees,h,k]

lemma wt_sum (p : I → V → Prop) : ∑ i, wt (p i) = ∑ x, 26 * ∑ i, bit (p i x) := by
  simp only [wt,mul_sum]
  exact sum_comm

include h in
lemma many_dark : Fintype.card V < wt C.dark := by
  have hu := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ =>
    h.gap _ _ (C.distinct h i) (C.apart h i))
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hu
  have hb : (∑ _x : V, 26) + (∑ i, wt (G.Adj (C.v i))) ≤ wt C.dark +
      ∑ i, wt (fun v => G.Adj (C.v i) v ∨ G.Adj (C.v (i+2)) v) := by
    rw [wt_sum (fun i => G.Adj (C.v i)),
      wt_sum (fun i v => G.Adj (C.v i) v ∨ G.Adj (C.v (i+2)) v), wt,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have ht := dark_bool _ (C.legal_pattern h x)
    simp only [bit_pattern,bit_dark,bit_union] at ht
    omega
  rw [sum_const,card_univ,smul_eq_mul] at hb
  omega

include h in
lemma spill_bound (z : V) (hz : C.dark z) :
    wt (C.B z) + wt (C.Z z) + 3 * wt (G.Adj z) < 25 * Fintype.card V := by
  have hl : 5 * wt (G.Adj z) < (∑ i, cn G z (C.v i)) + 25 * Fintype.card V := by
    have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      (fun i _ => (common h z (C.v i) (fun he => hz i he.symm)).2)
    rw [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul] at hh
    omega
  have hu : (∑ i, cn G z (C.v i)) + wt (C.B z) + wt (C.Z z) ≤ 2 * wt (G.Adj z) := by
    unfold cn
    rw [wt_sum (fun i v => G.Adj z v ∧ G.Adj (C.v i) v), wt, wt, wt,
      ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : G.Adj z x
    · have ht := spill_bool _ (C.legal_pattern h x)
      simp only [bit_pattern, bit_spill, bit_dark] at ht
      simp only [B,Z,hx,true_and,show bit True = 1 by simp [bit]]
      omega
    · simp [hx,B,Z,bit]
  omega


include h in
lemma spill_small (z : V) (hz : C.dark z) :
    wt (C.B z) < Fintype.card V ∧ 2 * wt (C.Z z) < Fintype.card V := by
  have hh := C.spill_bound h z hz
  have hb : wt (C.Z z) ≤ wt (C.B z) :=
    wt_mono fun _ hx => ⟨hx.1,fun i hi => hx.2 _ hi.1⟩
  have := h.mind z
  omega

include h in
lemma y_bounds (z : V) (hz : C.dark z) (i : I) :
    Fintype.card V < wt (C.Y z i) ∧ wt (C.Y z i) + wt (C.B z) < 3 * Fintype.card V := by
  have hc (j : I) := (common h z (C.v j) (fun he => hz j he.symm)).2
  have hm := h.mind z
  have hb := (C.spill_small h z hz).1
  constructor
  · have hh : cn G z (C.v (i+4)) + cn G z (C.v i) + cn G z (C.v (i+1)) ≤
        wt (G.Adj z) + wt (C.Y z i) := by
      unfold cn wt
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases hx : G.Adj (C.v i) x
      · have hl := noTri h (show G.Adj (C.v (i+4)) (C.v i) by simpa only [turn] using C.edges (i+4))
          hx.symm
        have hr := noTri h (C.edges i).symm hx.symm
        simp [bit,hl,hr,hx]
      · by_cases h1 : G.Adj (C.v (i+4)) x <;> by_cases h2 : G.Adj (C.v (i+1)) x <;>
          simp [Y,pair,sees,bit,h1,h2,hx]
    have := hc (i+4)
    have := hc i
    have := hc (i+1)
    omega
  · have hh : cn G z (C.v (i+2)) + cn G z (C.v (i+3)) + wt (C.Y z i) ≤ wt (G.Adj z) := by
      unfold cn wt
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro x _
      have hed (j : I) : G.Adj (C.v j) x → ¬G.Adj (C.v (j+1)) x :=
        fun hx hy => noTri h hx hy (C.edges j)
      have h12 := hed (i+1)
      have h23 := hed (i+2)
      have h34 := hed (i+3)
      rw [show i+1+1=i+2 by exact (show ∀ j : I, j+1+1=j+2 by decide) i] at h12
      rw [show i+2+1=i+3 by exact (show ∀ j : I, j+2+1=j+3 by decide) i] at h23
      rw [show i+3+1=i+4 by exact (show ∀ j : I, j+3+1=j+4 by decide) i] at h34
      by_cases h2 : G.Adj (C.v (i+2)) x
      · simp [Y,pair,sees,bit,h2,h23 h2,mt h12 (not_not.mpr h2)]
      by_cases h3 : G.Adj (C.v (i+3)) x
      · simp [Y,pair,sees,bit,h2,h3,h34 h3]
      by_cases hg : G.Adj z x <;> simp [Y,bit,hg,h2,h3]
      split <;> omega
    have := hc (i+2)
    have := hc (i+3)
    omega

include h in
lemma meet_two {z : V} (hz : C.dark z) {w : V} (hw : ¬ G.Adj z w) (i : I) :
    ∃ j, j ≠ i ∧ ∃ x, C.Y z j x ∧ G.Adj w x := by
  by_contra hn
  have hh : cn G z w ≤ wt (fun x => C.Y z i x ∨ C.B z x) := by
    refine wt_mono fun x hx => ?_
    by_cases hsp : C.spill x
    · exact Or.inr ⟨hx.1,hsp⟩
    unfold spill at hsp
    push Not at hsp
    obtain ⟨j,hj⟩ := hsp
    by_cases he : j = i
    · exact Or.inl ⟨hx.1,he ▸ hj⟩
    exact (hn ⟨j,he,x,⟨hx.1,hj⟩,hx.2⟩).elim
  have hu := wt_union (C.Y z i) (C.B z)
  have := (C.y_bounds h z hz i).2
  have := (common h z w hw).1
  omega

include h in
lemma pair_adj {x y : V} {i j : I} (hx : C.pair x i) (hy : C.pair y j)
    (he : G.Adj x y) : j = i+1 ∨ j = i+4 := by
  have hidx : ∀ i j : I, j = i+1 ∨ j = i+4 ∨ j+1=i+1 ∨ j+4=i+1 ∨ j+1=i+4 := by decide
  rcases hidx i j with h1|h1|h1|h1|h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact (noTri h (show G.Adj (C.v (j+1)) x by rw [h1]; exact hx.2).symm hy.2.symm he).elim
  · exact (noTri h (show G.Adj (C.v (j+4)) x by rw [h1]; exact hx.2).symm hy.1.symm he).elim
  · exact (noTri h (show G.Adj (C.v (j+1)) x by rw [h1]; exact hx.1).symm hy.2.symm he).elim

include h in
lemma force_next {z : V} (hz : C.dark z) {x : V} {i : I} (hx : C.pair x i)
    (hn : ¬ G.Adj z x) : ∃ y, C.Y z (i+1) y ∧ G.Adj x y := by
  obtain ⟨j,hj,y,hy,he⟩ := C.meet_two h hz hn (i+4)
  have heq := (C.pair_adj h hx hy.2 he).resolve_right hj
  exact ⟨y,heq ▸ hy,he⟩

omit [Fintype V] in
lemma cyclic (P : I → Prop) (i : I) (hi : P i) (hs : ∀ j, P j → P (j+1)) :
    ∀ j, P j := by
  have hc : ∀ i j : I, j=i ∨ j=i+1 ∨ j=i+1+1 ∨ j=i+1+1+1 ∨ j=i+1+1+1+1 := by decide
  intro j
  rcases hc i j with rfl|rfl|rfl|rfl|rfl
  · exact hi
  · exact hs _ hi
  · exact hs _ (hs _ hi)
  · exact hs _ (hs _ (hs _ hi))
  · exact hs _ (hs _ (hs _ (hs _ hi)))

include h in
lemma overlap_one {z z' : V} (f : I → V) (hf : ∀ i, C.pair (f i) i)
    (hf' : ∀ i, G.Adj z' (f i)) (x : V) :
    (∑ i, bit (G.Adj z x ∧ G.Adj (f i) x)) + 2 * bit (G.Adj z x ∧ G.Adj z' x) ≤
      2 * bit (G.Adj z x) + 5 * bit (C.B z x) := by
  by_cases hx : G.Adj z x
  · by_cases hx' : G.Adj z' x
    · have h0 (i : I) : ¬G.Adj (f i) x := noTri h (hf' i).symm hx'.symm
      simp [hx,hx',h0,bit]
    simp only [hx,hx',true_and, B, show bit False = 0 by simp [bit],
      show bit True = 1 by simp [bit]]
    by_cases hsp : C.spill x
    · have hu : ∑ i, bit (G.Adj (f i) x) ≤ ∑ _ : I, 1 := by
        refine sum_le_sum fun i _ => ?_
        unfold bit; split <;> omega
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
      rw [show bit (C.spill x) = 1 by simp [bit,hsp]]
      omega
    unfold spill at hsp
    push Not at hsp
    obtain ⟨j,hj⟩ := hsp
    have hu : ∑ i, bit (G.Adj (f i) x) ≤
        ∑ i : I, ((if i = j+1 then 1 else 0) + (if i = j+4 then 1 else 0)) := by
      apply sum_le_sum
      intro i _
      by_cases he : G.Adj (f i) x
      · rcases C.pair_adj h hj (hf i) he.symm with h1|h1 <;> simp [bit,h1] <;> split <;> omega
      · simp [bit,he]
    rw [sum_add_distrib] at hu
    simp at hu
    omega
  · simp [hx,bit]

include h in
lemma shared {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') (i : I) (x : V)
    (hx : C.Y z' i x) : G.Adj z x := by
  by_contra hn
  let P (j : I) := ∃ y, C.Y z' j y ∧ ¬G.Adj z y
  have hall : ∀ j, P j := by
    refine cyclic P i ⟨x,hx,hn⟩ ?_
    intro j hj
    obtain ⟨y,hy,hzy⟩ := hj
    have next (l : I) (hl : P l) : P (l+1+1) := by
      obtain ⟨u,hu,hzu⟩ := hl
      obtain ⟨v,hv,he⟩ := C.force_next h hz hu.2 hzu
      have hn' : ¬ G.Adj z' v := noTri h hu.1 he.symm
      obtain ⟨t,ht,het⟩ := C.force_next h hz' hv.2 hn'
      exact ⟨t,ht,noTri h hv.1 het.symm⟩
    have hp := next _ (next _ (next j ⟨y,hy,hzy⟩))
    rw [show j+1+1+1+1+1+1 = j+1 from (show ∀ l : I, l+1+1+1+1+1+1 = l+1 by decide) j] at hp
    exact hp
  choose f hf hnot using hall
  have hu : (∑ j, cn G z (f j)) + 2 * cn G z z' ≤ 2 * wt (G.Adj z) + 5 * wt (C.B z) := by
    unfold cn
    rw [wt_sum (fun j v => G.Adj z v ∧ G.Adj (f j) v), wt, wt, wt, mul_sum, mul_sum,
      mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hh := C.overlap_one h (z := z) (z' := z') f (fun j => (hf j).2) (fun j => (hf j).1) v
    omega
  have hl := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun j _ => (common h z (f j) (hnot j)).1)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hl
  have := C.spill_bound h z hz
  have := h.mind z
  have := (common h z z' hne).1
  omega

include h in
lemma shared_all {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') (x : V)
    (hx : G.Adj z' x) : G.Adj z x := by
  by_contra hn
  have hh : cn G z x ≤ wt (C.B z) := by
    refine wt_mono fun w hw => ⟨hw.1,fun i hi => ?_⟩
    exact noTri h hx hw.2.symm (C.shared h hz' hz (mt Adj.symm hne) i w ⟨hw.1,hi⟩)
  have := (C.spill_small h z hz).1
  have := (common h z x hn).1
  omega

include h in
lemma twins_of_nonadj {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') :
    G.Adj z = G.Adj z' := by
  funext x
  exact propext ⟨C.shared_all h hz' hz (mt Adj.symm hne) x, C.shared_all h hz hz' hne x⟩

include h in
/-- All vertices missing a given pentagon are twins. No regularity is assumed. -/
theorem twins {z z' : V} (hz : C.dark z) (hz' : C.dark z') :
    G.Adj z = G.Adj z' := by
  have hw : ∃ w, C.dark w ∧ ¬G.Adj z w ∧ ¬G.Adj z' w := by
    by_contra hn
    have hu : wt C.dark ≤ wt (fun w => C.Z z w ∨ C.Z z' w) := by
      apply wt_mono
      intro w hd
      by_cases he : G.Adj z w
      · exact Or.inl ⟨he,hd⟩
      exact Or.inr ⟨Classical.byContradiction fun hne => hn ⟨w,hd,he,hne⟩,hd⟩
    have := wt_union (C.Z z) (C.Z z')
    have := (C.spill_small h z hz).2
    have := (C.spill_small h z' hz').2
    have := C.many_dark h
    omega
  obtain ⟨w,hd,hw,hw'⟩ := hw
  exact (C.twins_of_nonadj h hz hd hw).trans (C.twins_of_nonadj h hz' hd hw').symm

omit [Fintype V] in
lemma next4 (i : I) : i + 1 + 4 = i := by revert i; decide

def substitute (C : Cycle G) (y : I → V) (hy : ∀ i, C.pair (y i) i)
    (p : I → Prop) (hp : ∀ i, p i → ¬p (i+1)) : Cycle G where
  v i := if p i then y i else C.v i
  edges i := by
    by_cases h : p i
    · simpa only [h, hp i h, ↓reduceIte] using (hy i).2.symm
    by_cases h' : p (i+1)
    · simpa only [h, h', ↓reduceIte, sees, next4] using (hy (i+1)).1
    simpa only [h,h',↓reduceIte] using C.edges i

include h in
lemma pair_only {x : V} {i : I} (hx : C.pair x i) {j : I} (hj : C.sees x j) :
    j = i+1 ∨ j = i+4 := by
  have he : ∀ i j : I, j=i+1 ∨ j=i+4 ∨ j=i ∨ j=i+1+1 ∨ j+1=i+4 := by decide
  rcases he i j with hh|hh|hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr hh
  · subst j; exact (noTri h hj hx.2 (C.edges i)).elim
  · subst j; exact (noTri h hx.2 hj (C.edges (i+1))).elim
  · exact (noTri h hj hx.1 (by simpa only [hh] using C.edges j)).elim

include h in
lemma y_twins {z : V} (hz : C.dark z) (i : I) (x x' : V) (hx : C.Y z i x)
    (hx' : C.Y z i x') : G.Adj x = G.Adj x' := by
  have hy : ∀ j, ∃ t, C.Y z j t :=
    fun j => wt_pos (lt_of_le_of_lt (Nat.zero_le _) (C.y_bounds h z hz j).1)
  choose y hy using hy
  let p (j : I) := j = i+1 ∨ j = i+4
  have hp : ∀ j, p j → ¬p (j+1) :=
    (show ∀ i j : I, (j=i+1 ∨ j=i+4) → ¬(j+1=i+1 ∨ j+1=i+4) by decide) i
  let D := C.substitute y (fun j => (hy j).2) p hp
  have hd (t : V) (ht : C.Y z i t) : D.dark t := by
    intro j hj
    dsimp only [D,sees,substitute] at hj
    split at hj
    · exact noTri h (hy j).1.symm ht.1.symm hj
    · rename_i hn
      exact hn (C.pair_only h ht.2 hj)
  exact D.twins h (hd x hx) (hd x' hx')

def W (C : Cycle G) (y : I → V) (i : I) (x : V) :=
  C.sees x i ∧ (∀ j, C.sees x j → j = i) ∧ ¬G.Adj (y i) x

include h in
lemma w_class {z : V} (hz : C.dark z) (y : I → V) (hy : ∀ i, C.Y z i (y i)) (i : I) :
    Fintype.card V < wt (C.W y i) ∧
    ∀ x, C.W y i x → ¬G.Adj z x := by
  let D := C.substitute y (fun j => (hy j).2) (fun j => j=i)
    (fun j => (show ∀ j i : I, j=i → j+1 ≠ i by decide) j i)
  have he (x : V) : D.dark x ↔ C.W y i x := by
    dsimp only [D,dark,sees,substitute]
    constructor
    · intro hd
      have hno : ¬ G.Adj (y i) x := by simpa using hd i
      have hall (j : I) (hj : C.sees x j) : j = i := by
        by_contra hn
        have := hd j
        simp only [hn, ↓reduceIte] at this
        exact this hj
      refine ⟨?_,hall,hno⟩
      by_contra hn
      have hx : C.dark x := fun j hj => hn (hall j hj ▸ hj)
      exact hno (by rw [G.adj_comm, C.twins h hx hz]; exact (hy i).1)
    · rintro ⟨_,hs,hn⟩ j
      split
      · rename_i he; exact he.symm ▸ hn
      · rename_i he; exact fun h => he (hs j h)
  refine ⟨(D.many_dark h).trans_le (wt_mono fun x hx => (he x).mp hx), ?_⟩
  intro x hx hzx
  have hh : wt (C.W y i) ≤ wt (C.B z) := by
    apply wt_mono
    intro t ht
    have hg : G.Adj z t := by
      rw [G.adj_comm, D.twins h ((he t).mpr ht) ((he x).mpr hx)]
      exact hzx.symm
    refine ⟨hg,fun j hj => ?_⟩
    exact (show ∀ j : I, j+4 ≠ j+1 by decide) j ((ht.2.1 _ hj.1).trans (ht.2.1 _ hj.2).symm)
  exact ((D.many_dark h).trans_le (wt_mono fun x hx => (he x).mp hx)).not_ge
    (hh.trans (C.spill_small h z hz).1.le)

include h in
lemma w_hits {z : V} (hz : C.dark z) {y : I → V} (hy : ∀ i, C.Y z i (y i))
    {i : I} {w : V} (hw : C.W y i w) {j : I} (hj : j = i+2 ∨ j = i+3) :
    G.Adj w (y j) := by
  have hn := (C.w_class h hz y hy i).2 w hw
  have hidx : ∀ i j k : I, (j=i+2 ∨ j=i+3) →
      ∀ l : I, l ≠ k → (k=i+2 ∨ k=i+3) → l=i ∨ l+1=i ∨ l+4=i ∨ l=j ∨ j=k := by decide
  obtain ⟨k,hk,hjk⟩ : ∃ k : I, (k=i+2 ∨ k=i+3) ∧ j ≠ k := by
    exact (show ∀ i j : I, j=i+2 ∨ j=i+3 → ∃ k : I, (k=i+2 ∨ k=i+3) ∧ j ≠ k by decide) i j hj
  obtain ⟨l,hl,x,hx,he⟩ := C.meet_two h hz hn k
  have hadj : G.Adj (y l) w := by rw [C.y_twins h hz l _ _ (hy l) hx]; exact he.symm
  rcases hidx i j k hj l hl hk with h1|h1|h1|h1|h1
  · subst l; exact (hw.2.2 hadj).elim
  · have hh : G.Adj (C.v i) (y l) := by rw [← h1]; exact (hy l).2.2
    exact (noTri h hw.1.symm hh.symm hadj.symm).elim
  · have hh : G.Adj (C.v i) (y l) := by rw [← h1]; exact (hy l).2.1
    exact (noTri h hw.1.symm hh.symm hadj.symm).elim
  · subst l; exact hadj.symm
  · exact (hjk h1).elim

include h in
lemma w_edge {z : V} (hz : C.dark z) {y : I → V} (hy : ∀ i, C.Y z i (y i))
    (w : I → V) (hw : ∀ i, C.W y i (w i)) (i : I) : G.Adj (w i) (w (i+2)) := by
  have hidx : ∀ i j : I, j ≠ i+1 → (j=i+2 ∨ j=i+3) ∨ (j=i+2+2 ∨ j=i+2+3) := by decide
  have avoid (v : V) (hv : G.Adj (w i) v) (hv' : G.Adj (w (i+2)) v) (j : I) (hj : j ≠ i+1) :
      ¬G.Adj v (y j) := by
    rcases hidx i j hj with h1|h1
    · exact noTri h hv.symm (C.w_hits h hz hy (hw i) h1).symm
    · exact noTri h hv'.symm (C.w_hits h hz hy (hw (i+2)) h1).symm
  by_contra hn
  have he : cn G (w i) (w (i+2)) ≤ wt (C.B z) := by
    apply wt_mono
    intro v hv
    have hzv : G.Adj z v := by
      by_contra hvz
      obtain ⟨j,hj,t,ht,hvt⟩ := C.meet_two h hz hvz (i+1)
      apply avoid v hv.1 hv.2 j hj
      rw [G.adj_comm,C.y_twins h hz j _ _ (hy j) ht]
      exact hvt.symm
    refine ⟨hzv,fun j hj => ?_⟩
    have hn' (l : I) (hl : j=l+4 ∨ j=l+1) : ¬ G.Adj (w l) v := by
      have hh : C.sees v l := by
        rcases hl with h1|h1
        · subst j; simpa only [turn] using hj.2
        · subst j; simpa only [next4] using hj.1
      exact noTri h (hw l).1.symm hh.symm
    have hj0 : j ≠ i := by
      intro he; subst j
      apply (hw i).2.2
      rw [C.y_twins h hz i _ _ (hy i) ⟨hzv,hj⟩]
      exact hv.1.symm
    have hj2 : j ≠ i+2 := by
      intro he; subst j
      apply (hw (i+2)).2.2
      rw [C.y_twins h hz (i+2) _ _ (hy (i+2)) ⟨hzv,hj⟩]
      exact hv.2.symm
    rcases (show ∀ i j : I, j ≠ i → j ≠ i+2 → (j=i+4 ∨ j=i+1) ∨
      (j=i+2+4 ∨ j=i+2+1) by decide) i j hj0 hj2 with ha|ha
    · exact hn' i ha hv.1
    · exact hn' (i+2) ha hv.2
  have := (C.spill_small h z hz).1
  have := (common h _ _ hn).1
  omega


end Cycle
abbrev Site := Fin 16
def plus (i j : Site) : Site := ⟨(i.val ^^^ j.val) % 16, Nat.mod_lt _ (by decide)⟩
def link (i j : Site) : Bool :=
  match (plus i j).val with
  | 1 | 2 | 4 | 8 | 15 => true
  | _ => false

lemma link_symm : ∀ i j, link i j = link j i := by decide
lemma link_irrefl : ∀ i, link i i = false := by decide
set_option maxHeartbeats 2000000 in
lemma translate : ∀ i j k, link (plus i j) (plus i k) = link j k := by decide
lemma cancel : ∀ i j, plus i (plus i j) = j := by decide
lemma two_step : ∀ i j, link i j = false → ∃ k, link i k = true ∧ link j k = true := by decide
lemma separate : ∀ i j, i ≠ j → ∃ k, link i k ≠ link j k := by decide

structure Copy (G : SimpleGraph V) where
  f : Site → V
  edges : ∀ i j, link i j = true → G.Adj (f i) (f j)

variable (Q : Copy G)
include h in
lemma Copy.iff_link (i j : Site) : G.Adj (Q.f i) (Q.f j) ↔ link i j = true := by
  refine ⟨fun he => ?_, Q.edges i j⟩
  by_contra hn
  obtain ⟨k,hi,hj⟩ := two_step i j (Bool.eq_false_iff.mpr hn)
  exact (noTri h (Q.edges i k hi) (Q.edges j k hj)) he


def forward : Site → List Site := ![[1,2,4,8,15],
    [9,5],
    [13,10],
    [1,2,12],
    [5,11],
    [10,7],
    [2,4,7],
    [8,15,3],
    [10,9],
    [13,6],
    [11,14],
    [9,3],
    [4,8,14],
    [5,12],
    [15,1,6],
    [11,13]]

set_option maxHeartbeats 1000000 in
lemma orientation : ∀ i j, link i j = true → j ∈ forward i ∨ i ∈ forward j := by decide

include h in
set_option maxHeartbeats 2000000 in
theorem extract (C : Cycle G) : Nonempty (Copy G) := by
  obtain ⟨z,hz⟩ := wt_pos (lt_of_le_of_lt (Nat.zero_le _) (C.many_dark h))
  have hy : ∀ j, ∃ t, C.Y z j t :=
    fun j => wt_pos (lt_of_le_of_lt (Nat.zero_le _) (C.y_bounds h z hz j).1)
  choose y hy using hy
  have hw : ∀ j, ∃ t, C.W y j t :=
    fun j => wt_pos (lt_of_le_of_lt (Nat.zero_le _) (C.w_class h hz y hy j).1)
  choose w hw using hw
  let f : Site → V := ![z, y 0, y 1, w 3, y 2, C.v 1, w 4, w 1, y 3, C.v 4, C.v 2, C.v 3, w 0, C.v 0, w 2, y 4]
  have he (i j : Site) (hij : j ∈ forward i) : G.Adj (f i) (f j) := by
    fin_cases i <;> simp [forward] at hij
    · rcases hij with rfl|rfl|rfl|rfl|rfl
      · exact (hy 0).1
      · exact (hy 1).1
      · exact (hy 2).1
      · exact (hy 3).1
      · exact (hy 4).1
    · rcases hij with rfl|rfl
      · exact (hy 0).2.1.symm
      · exact (hy 0).2.2.symm
    · rcases hij with rfl|rfl
      · exact (hy 1).2.1.symm
      · exact (hy 1).2.2.symm
    · rcases hij with rfl|rfl|rfl
      · exact C.w_hits h hz hy (hw 3) (j := 0) (by decide)
      · exact C.w_hits h hz hy (hw 3) (j := 1) (by decide)
      · exact C.w_edge h hz hy w hw 3
    · rcases hij with rfl|rfl
      · exact (hy 2).2.1.symm
      · exact (hy 2).2.2.symm
    · rcases hij with rfl|rfl
      · exact C.edges 1
      · exact (hw 1).1
    · rcases hij with rfl|rfl|rfl
      · exact C.w_hits h hz hy (hw 4) (j := 1) (by decide)
      · exact C.w_hits h hz hy (hw 4) (j := 2) (by decide)
      · exact C.w_edge h hz hy w hw 4
    · rcases hij with rfl|rfl|rfl
      · exact C.w_hits h hz hy (hw 1) (j := 3) (by decide)
      · exact C.w_hits h hz hy (hw 1) (j := 4) (by decide)
      · exact C.w_edge h hz hy w hw 1
    · rcases hij with rfl|rfl
      · exact (hy 3).2.1.symm
      · exact (hy 3).2.2.symm
    · rcases hij with rfl|rfl
      · exact C.edges 4
      · exact (hw 4).1
    · rcases hij with rfl|rfl
      · exact C.edges 2
      · exact (hw 2).1
    · rcases hij with rfl|rfl
      · exact C.edges 3
      · exact (hw 3).1
    · rcases hij with rfl|rfl|rfl
      · exact C.w_hits h hz hy (hw 0) (j := 2) (by decide)
      · exact C.w_hits h hz hy (hw 0) (j := 3) (by decide)
      · exact C.w_edge h hz hy w hw 0
    · rcases hij with rfl|rfl
      · exact C.edges 0
      · exact (hw 0).1
    · rcases hij with rfl|rfl|rfl
      · exact C.w_hits h hz hy (hw 2) (j := 4) (by decide)
      · exact C.w_hits h hz hy (hw 2) (j := 0) (by decide)
      · exact C.w_edge h hz hy w hw 2
    · rcases hij with rfl|rfl
      · exact (hy 4).2.1.symm
      · exact (hy 4).2.2.symm
  refine ⟨f, fun i j hij => ?_⟩
  exact (orientation i j hij).elim (he i j) (fun h => (he j i h).symm)


/-- A fixed list of pentagons covering all possible independent supports
by their complements. The case split below is a decision tree. -/
def rings : Fin 22 → I → Site := ![![13,5,10,11,9],
    ![12,4,11,10,8],
    ![15,7,8,9,11],
    ![14,6,9,8,10],
    ![9,1,14,15,13],
    ![8,0,15,14,12],
    ![11,3,12,13,15],
    ![10,2,13,12,14],
    ![5,13,2,3,1],
    ![4,12,3,2,0],
    ![7,15,0,1,3],
    ![6,14,1,0,2],
    ![1,9,6,7,5],
    ![0,8,7,6,4],
    ![3,11,4,5,7],
    ![2,10,5,4,6],
    ![0,1,5,10,8],
    ![0,1,9,11,4],
    ![2,3,7,8,10],
    ![2,3,11,9,6],
    ![4,6,14,15,11],
    ![3,7,6,14,12]]
def root : Fin 22 → Site := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,6,7,4,5,8,0]

lemma ring_adj : ∀ k i, link (rings k i) (rings k (i+1)) = true := by decide
lemma root_dark : ∀ k i, link (rings k i) (root k) = false := by decide

set_option maxHeartbeats 1500000 in
theorem cover (P : Site → Prop) (hn : ∀ i j, link i j = true → P i → ¬P j) :
    ∃ k, ∀ i, ¬ P (rings k i) := by
  by_cases h0 : P 0
  · by_cases h10 : P 10
    · by_cases h6 : P 6
      · refine ⟨2, ?_⟩
        intro i
        fin_cases i
        · exact hn 0 15 (by decide) h0
        · exact hn 6 7 (by decide) h6
        · exact hn 10 8 (by decide) h10
        · exact hn 6 9 (by decide) h6
        · exact hn 10 11 (by decide) h10
      · refine ⟨20, ?_⟩
        intro i
        fin_cases i
        · exact hn 0 4 (by decide) h0
        · exact h6
        · exact hn 10 14 (by decide) h10
        · exact hn 0 15 (by decide) h0
        · exact hn 10 11 (by decide) h10
    · by_cases h3 : P 3
      · refine ⟨1, ?_⟩
        intro i
        fin_cases i
        · exact hn 3 12 (by decide) h3
        · exact hn 0 4 (by decide) h0
        · exact hn 3 11 (by decide) h3
        · exact h10
        · exact hn 0 8 (by decide) h0
      · by_cases h7 : P 7
        · refine ⟨15, ?_⟩
          intro i
          fin_cases i
          · exact hn 0 2 (by decide) h0
          · exact h10
          · exact hn 7 5 (by decide) h7
          · exact hn 0 4 (by decide) h0
          · exact hn 7 6 (by decide) h7
        · refine ⟨18, ?_⟩
          intro i
          fin_cases i
          · exact hn 0 2 (by decide) h0
          · exact h3
          · exact h7
          · exact hn 0 8 (by decide) h0
          · exact h10
  · by_cases h5 : P 5
    · by_cases h9 : P 9
      · refine ⟨13, ?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact hn 9 8 (by decide) h9
        · exact hn 5 7 (by decide) h5
        · exact hn 9 6 (by decide) h9
        · exact hn 5 4 (by decide) h5
      · by_cases h11 : P 11
        · refine ⟨10, ?_⟩
          intro i
          fin_cases i
          · exact hn 5 7 (by decide) h5
          · exact hn 11 15 (by decide) h11
          · exact h0
          · exact hn 5 1 (by decide) h5
          · exact hn 11 3 (by decide) h11
        · refine ⟨17, ?_⟩
          intro i
          fin_cases i
          · exact h0
          · exact hn 5 1 (by decide) h5
          · exact h9
          · exact h11
          · exact hn 5 4 (by decide) h5
    · by_cases h6 : P 6
      · by_cases h3 : P 3
        · refine ⟨17, ?_⟩
          intro i
          fin_cases i
          · exact h0
          · exact hn 3 1 (by decide) h3
          · exact hn 6 9 (by decide) h6
          · exact hn 3 11 (by decide) h3
          · exact hn 6 4 (by decide) h6
        · by_cases h8 : P 8
          · refine ⟨9, ?_⟩
            intro i
            fin_cases i
            · exact hn 6 4 (by decide) h6
            · exact hn 8 12 (by decide) h8
            · exact h3
            · exact hn 6 2 (by decide) h6
            · exact hn 8 0 (by decide) h8
          · by_cases h10 : P 10
            · refine ⟨14, ?_⟩
              intro i
              fin_cases i
              · exact h3
              · exact hn 10 11 (by decide) h10
              · exact hn 6 4 (by decide) h6
              · exact hn 10 5 (by decide) h10
              · exact hn 6 7 (by decide) h6
            · refine ⟨18, ?_⟩
              intro i
              fin_cases i
              · exact hn 6 2 (by decide) h6
              · exact h3
              · exact hn 6 7 (by decide) h6
              · exact h8
              · exact h10
      · by_cases h1 : P 1
        · by_cases h8 : P 8
          · refine ⟨21, ?_⟩
            intro i
            fin_cases i
            · exact hn 1 3 (by decide) h1
            · exact hn 8 7 (by decide) h8
            · exact h6
            · exact hn 1 14 (by decide) h1
            · exact hn 8 12 (by decide) h8
          · by_cases h10 : P 10
            · refine ⟨19, ?_⟩
              intro i
              fin_cases i
              · exact hn 10 2 (by decide) h10
              · exact hn 1 3 (by decide) h1
              · exact hn 10 11 (by decide) h10
              · exact hn 1 9 (by decide) h1
              · exact h6
            · refine ⟨3, ?_⟩
              intro i
              fin_cases i
              · exact hn 1 14 (by decide) h1
              · exact h6
              · exact hn 1 9 (by decide) h1
              · exact h8
              · exact h10
        · by_cases h8 : P 8
          · refine ⟨12, ?_⟩
            intro i
            fin_cases i
            · exact h1
            · exact hn 8 9 (by decide) h8
            · exact h6
            · exact hn 8 7 (by decide) h8
            · exact h5
          · by_cases h10 : P 10
            · refine ⟨11, ?_⟩
              intro i
              fin_cases i
              · exact h6
              · exact hn 10 14 (by decide) h10
              · exact h1
              · exact h0
              · exact hn 10 2 (by decide) h10
            · refine ⟨16, ?_⟩
              intro i
              fin_cases i
              · exact h0
              · exact h1
              · exact h5
              · exact h10
              · exact h8

include h in
theorem Copy.complete (x : V) : ∃ i, G.Adj x = G.Adj (Q.f i) := by
  obtain ⟨k,hk⟩ := cover (fun i => G.Adj (Q.f i) x) (fun i j he hi hj =>
    noTri h hi hj (Q.edges i j he))
  let C : Cycle G := ⟨fun i => Q.f (rings k i), fun i => Q.edges _ _ (ring_adj k i)⟩
  refine ⟨root k, C.twins h hk ?_⟩
  intro i hi
  have he := (Q.iff_link h (rings k i) (root k)).mp hi
  rw [root_dark] at he
  contradiction

end SparseHalf.Dark
