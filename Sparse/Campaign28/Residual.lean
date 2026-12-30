import Sparse.Campaign28.Directed
import Sparse.Campaign28.Flat
import Sparse.Campaign28.TwoStep
import Sparse.Campaign28.Thin

/-!
Necessary conditions for a counterexample after triangle-free saturation.
The three order-seven SOS inputs are the observables in the Case B certificate.
The SOS itself is separate.
-/
open SimpleGraph Finset
noncomputable section
namespace SparseHalf
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem subgraph_good {H : SimpleGraph V} (le : G ≤ H) (h : Good H) : Good G := by
  obtain ⟨s,hs,he⟩ := h
  have hh : G.induce s ≤ H.induce s := fun _ _ h => le h
  exact ⟨s,hs,le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (edgeSet_mono hh))) he⟩

omit [Fintype V] in
lemma saturated (h : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (x y : V) (hne : x ≠ y) (hn : ¬ G.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
  by_contra bad
  let H := G ⊔ edge x y
  have he {u v w : V} (hu : (edge x y).Adj u v)
      (hv : H.Adj u w) (hw : H.Adj v w) : False := by
    have hu' := hv.ne
    have hv' := hw.ne
    rw [edge_adj] at hu
    simp only [H,sup_adj,edge_adj] at hv hw
    rcases hu.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bad ⟨w, by tauto, by tauto⟩
    · exact bad ⟨w, by tauto, by tauto⟩
  have hf : H.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp ht
    have ha := hab
    have hb := hac
    have hc := hbc
    rw [show H = G ⊔ edge x y by rfl, sup_adj] at ha hb hc
    exact ha.elim (fun e => hb.elim (fun f => hc.elim (fun g =>
      G.isIndepSet_neighborSet_of_triangleFree h.1 a e f g.ne g)
      (fun p => he p hab.symm hac.symm)) (fun p => he p hab hbc.symm)) (fun p => he p hac hbc)
  exact hn (h.2 hf le_sup_left ((sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩))))

lemma thick (bad : ¬Good G) (s : Set V) (hs : Fintype.card V ≤ 2 * s.ncard) :
    4 * s.ncard ^ 2 < 50 * (G.induce s).edgeSet.ncard := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have h₀ : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have hz := mark_form G (∅ : Set V)
    simp [form,mark] at hz
    exact bad ⟨∅,by omega,by simp [hz]⟩
  let c := (Fintype.card V : ℝ) / (2 * s.ncard)
  have hp : (0 : ℝ) < s.ncard := by exact_mod_cast (show 0 < s.ncard by omega)
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hc : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold c; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hs)⟩
  have hw (i : V) : c * mark s i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i ∈ s <;> simp [mark,h,hc]
  have hm : (Fintype.card V : ℝ) ≤ 2 * mass (fun i => c * mark s i) := by
    rw [mass,←mul_sum,mark_sum]
    unfold c
    apply le_of_eq
    field_simp
  have h := all_weights_expensive G bad _ hw hm
  rw [form_scale,mark_form] at h
  unfold c at h
  field_simp at h
  have hh : 4 * (s.ncard : ℝ)^2 < 50 * (G.induce s).edgeSet.ncard := by linarith
  exact_mod_cast hh

def CaseB : Prop := ∀ x y, x ≠ y → ¬G.Adj x y →
  2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V

theorem sos_inputs (tf : G.CliqueFree 3) (bad : ¬Good G) (hu : CaseB G) :
    (∀ x, 5 * (G.neighborSet x).ncard < 2 * Fintype.card V) ∧
    ∀ x y, ¬ G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V ∧
      let R := (G.neighborSet x ∪ G.neighborSet y)ᶜ
      4 * R.ncard ^ 2 < 50 * (G.induce R).edgeSet.ncard := by
  have hd (x : V) : 5 * (G.neighborSet x).ncard < 2 * Fintype.card V :=
    lt_of_not_ge fun h => bad (large_independent G tf _ (G.isIndepSet_neighborSet_of_triangleFree tf x) h)
  refine ⟨hd,fun x y hn => ?_⟩
  have hh : 2 * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V := by
    by_cases he : x = y
    · subst y; rw [Set.union_self]; have := hd x; omega
    exact hu _ _ he hn
  refine ⟨hh,thick G bad _ ?_⟩
  have := Set.ncard_add_ncard_compl (G.neighborSet x ∪ G.neighborSet y)
  rw [Nat.card_eq_fintype_card] at this
  omega


/-- In a maximal triangle-free counterexample these local obstructions hold
simultaneously. The last two disjunctions retain information at equality. -/
structure Residual : Prop where
  tf : G.CliqueFree 3
  diameter : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  independence : ∀ s : Set V, G.IsIndepSet s → 5 * s.ncard < 2 * Fintype.card V
  core : ∀ R : Set V, ∀ g : V → Penta.I, Penta.Clean G R g → Fintype.card V < 10000 * R.ncard
  around : ∀ x, (∀ i, Flat.d G i ≤ Flat.d G x) → ¬G.IsIndepSet (TwoStep.second G x)
  low_or_wide : (∃ x, 10 * Flat.d G x ≤ 3 * Fintype.card V) ∨
    ∃ x y, x ≠ y ∧ ¬G.Adj x y ∧ Fintype.card V ≤ 5 * Flat.gap G x y
  dark_or_wider : (∃ C : Dark.Cycle G, ∃ z, C.dark z) ∨
    ∃ x y, ¬G.Adj x y ∧ Fintype.card V < 5 * Flat.gap G x y
  deficit : ∀ δ : ℕ, (∀ x, δ ≤ Flat.d G x) →
    ∃ x y, ¬G.Adj x y ∧
      (Fintype.card V ≤ 5 * Flat.gap G x y ∨ 6*δ ≤ 4 * Flat.gap G x y + Fintype.card V)
  nonflat : ¬Flat.Exact G
  pair_tests : ∀ x y, ∀ s : Set V,
    (s = G.neighborSet x ∪ G.neighborSet y ∨ s = (G.neighborSet x ∪ G.neighborSet y)ᶜ) →
    Fintype.card V ≤ 2 * s.ncard → 4 * s.ncard ^ 2 < 50 * (G.induce s).edgeSet.ncard
  lower : 37 * Fintype.card V ^ 2 < 400 * G.edgeSet.ncard
  low_in_B : CaseB G → ∃ x, 10 * Flat.d G x ≤ 3 * Fintype.card V

theorem residual_of_maximal (h : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (bad : ¬Good G) : Residual G := by
  have tf := h.1
  have hd := saturated G h
  refine ⟨tf,hd,fun s hs => lt_of_not_ge (fun hh => bad (large_independent G tf s hs hh)),
    fun R g hc => lt_of_not_ge (fun hh => bad (Penta.pentagon_core G R g tf hc hh)),
    ?_,?_,?_,?_,fun he => bad (Flat.flat G tf he),fun _ _ s _ => thick G bad s,
    lt_of_not_ge (fun hh => bad (Thin.sparse G tf hh)),?_⟩
  · intro x hm hi
    obtain ⟨s,hs,he⟩ := TwoStep.at_maximum G tf x hm hi
    apply bad
    refine ⟨s,hs,?_⟩
    have hh : 50 * ((G.induce s).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
      linarith [sq_nonneg (Fintype.card V : ℝ)]
    exact_mod_cast hh
  · by_contra! hh
    exact bad (Threshold.directed tf hh.2 hh.1)
  · by_contra! hh
    refine bad (Flat.dominating G tf hd ?_ hh.2)
    intro C x
    by_contra! hn
    exact hh.1 C x hn
  · intro δ hδ
    by_contra! hw
    exact bad (Threshold.tradeoff tf δ hδ (fun x y hn => hw x y hn))
  · intro hu
    by_contra! hl
    obtain ⟨s,hs,he⟩ := Threshold.caseB tf hu hl
    exact bad ⟨s,by omega,by omega⟩

theorem erdos_128_of_residual
    (rest : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Residual G → Good G) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G bad tf
  obtain ⟨H,hle,hmax⟩ := Finite.exists_le_maximal (p := fun H : SimpleGraph V => H.CliqueFree 3) tf
  have hh : ¬Good H := by
    intro hg
    obtain ⟨s,hs,he⟩ := subgraph_good G hle hg
    exact (bad s hs).not_ge he
  exact hh (rest V H (residual_of_maximal H hmax hh))

end SparseHalf
