import BK9.Descent
import BK9.Transversal

/-!
# Finding a batch of members to process

A family of candidate sets may overlap. We use disjoint copies of the
candidates to apply the independent-transversal lemma, permitting different
classes to choose copies of the same original vertex.
-/

open Finset
namespace BK9.Linear

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d k : ℕ} {F A : Finset (Finset V)}

/-- No independent set meets all members of the supplied family. -/
def Obstructs (G : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  ∀ I, Indep G I → ∃ H ∈ F, Disjoint I H

/-- Union of the members of a family. -/
def covered (A : Finset (Finset V)) := A.biUnion id

omit [Fintype V] in
@[simp] theorem mem_covered {A : Finset (Finset V)} {x : V} :
    x ∈ covered A ↔ ∃ H ∈ A, x ∈ H := mem_biUnion

/-- The domination alternative gives a small union of candidate sets. -/
theorem small_union [Nonempty V] (hdeg : ∀ x, G.degree x ≤ k)
    (I : Finset (Finset V)) (Y : Finset V → Finset V)
    (hno : ¬ ∃ T, Indep G T ∧ ∀ H ∈ I, ∃ x ∈ T, x ∈ Y H) :
    ∃ B ⊆ I, B.Nonempty ∧ (B.biUnion Y).card ≤ 2*k*B.card := by
  classical
  let C (H : Finset V) := (Y H).image (fun x => (H,x))
  let R : SimpleGraph (Finset V × V) :=
    { Adj := fun a b => a.1 ≠ b.1 ∧ G.Adj a.2 b.2
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have edge (a b : Finset V × V) :
      s(a,b) ∈ R.edgeFinset ↔ a.1 ≠ b.1 ∧ G.Adj a.2 b.2 :=
    SimpleGraph.mem_edgeFinset.trans (R.mem_edgeSet)
  have cls {H : Finset V} {a : Finset V × V} (ha : a ∈ C H) : a.1 = H ∧ a.2 ∈ Y H := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨rfl,hx⟩
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ h₁ h₂ => h ((cls h₁).1.symm.trans (cls h₂).1)
  have hcross : ∀ i ∈ I, ∀ a ∈ C i, ∀ b ∈ C i, s(a,b) ∉ R.edgeFinset := by
    intro i _ a ha b hb e
    exact ((edge a b).mp e).1 ((cls ha).1.trans (cls hb).1.symm)
  have htrans : ¬ ∃ f, Transversal I C R.edgeFinset f := by
    rintro ⟨f,hf⟩
    apply hno
    refine ⟨I.image (fun i => (f i).2), ?_, fun H hH =>
      ⟨(f H).2, mem_image_of_mem _ hH, (cls (hf.1 H hH)).2⟩⟩
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    apply hf.2 i hi j hj
    apply (edge _ _).mpr
    refine ⟨?_,e⟩
    rw [(cls (hf.1 i hi)).1, (cls (hf.1 j hj)).1]
    rintro rfl
    exact e.ne rfl
  obtain ⟨B,hB,hne,X,hX⟩ := exists_dominated I C R.edgeFinset hdis hcross htrans
  refine ⟨B,hB,hne,?_⟩
  have sub : B.biUnion Y ⊆ X.biUnion (fun a => G.neighborFinset a.2) := by
    intro x hx
    obtain ⟨H,hH,hm⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,e⟩ := hX.2.2.1 H hH (H,x) (mem_image_of_mem _ hm)
    exact mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr ((edge _ _).mp e).2.symm⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ X.card * k := card_biUnion_le_card_mul _ _ _ (fun a _ => by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg _)
    _ ≤ (2 * B.card) * k := Nat.mul_le_mul_right _ (hX.2.1.trans (by omega))
    _ = _ := by ring

omit [DecidableRel G.Adj] in
/-- A single colour class in the covered vertices meets all processed members. -/
theorem hit_covered (host : Crit G (d+1) univ)
    (hc : ∀ H ∈ A, Crit G d H) (hu : covered A ≠ univ) :
    ∃ T ⊆ covered A, Indep G T ∧ ∀ H ∈ A, ¬ Disjoint T H := by
  obtain ⟨v,hv⟩ : ∃ v, v ∉ covered A := by
    by_contra! h
    exact hu (eq_univ_of_forall h)
  have hs : covered A ⊆ univ.erase v := fun x hx =>
    mem_erase.mpr ⟨fun he => hv (he ▸ hx),mem_univ _⟩
  obtain ⟨c,hc₁,hc₂⟩ := (host.2 v (mem_univ _)).mono hs
  let T := (covered A).filter (fun v => c v = d)
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact hc₂ a ha b hb e (ha'.trans hb'.symm)
  intro H hH hdis
  have sub : H ⊆ covered A := fun _ hx => mem_covered.mpr ⟨H,hH,hx⟩
  refine (hc H hH).1 ⟨c,?_,fun x hx y hy => hc₂ x (sub hx) y (sub hy)⟩
  intro x hx
  have hlt := hc₁ x (sub hx)
  have hne : c x ≠ d := fun h => disjoint_left.mp hdis (mem_filter.mpr ⟨sub hx,h⟩) hx
  omega

/-- A batch comes with a common small exceptional set. Every new vertex
outside it has a neighbour in the old union outside its own member. -/
theorem batch (hd : ∀ x, G.degree x ≤ d+2) (host : Crit G (d+1) univ)
    (hc : ∀ H ∈ F, Crit G d H) (hno : Obstructs G F)
    (ha : A ⊆ F) (hu : covered A ≠ univ) :
    ∃ B ⊆ F, B.Nonempty ∧ Disjoint A B ∧ ∃ Y : Finset V,
      Y.card ≤ 2*(d+2)*B.card ∧
      ∀ H ∈ B, ∀ x ∈ H, x ∉ covered A → x ∉ Y → 0 < degIn G (covered A \ H) x := by
  classical
  have : Nonempty V := by
    by_contra! h
    exact hu (eq_univ_of_forall fun x => isEmptyElim x)
  obtain ⟨T,hT,hi,hh⟩ := hit_covered host (fun H h => hc H (ha h)) hu
  let I := F.filter (Disjoint T)
  let C := fun H : Finset V => H.filter (fun x => x ∉ covered A ∧ degIn G T x = 0)
  have hmiss : ¬ ∃ J, Indep G J ∧ ∀ H ∈ I, ∃ x ∈ J, x ∈ C H := by
    rintro ⟨J,hJ,hits⟩
    let K := J.filter (fun x => degIn G T x = 0)
    have hn : ∀ x ∈ K, ∀ t ∈ T, ¬ G.Adj x t := by
      intro x hx t ht e
      have hp : 0 < degIn G T x := degIn_pos_iff.mpr ⟨t,ht,e⟩
      exact (Nat.ne_of_gt hp) (mem_filter.mp hx).2
    have hind : Indep G (T ∪ K) := by
      intro x hx y hy e
      rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
      · exact hi x h y g e
      · exact hn y g x h e.symm
      · exact hn x h y g e
      · exact hJ x (mem_filter.mp h).1 y (mem_filter.mp g).1 e
    obtain ⟨H,hH,hdis⟩ := hno _ hind
    obtain ⟨x,hx,hc'⟩ := hits H (mem_filter.mpr ⟨hH,hdis.mono_left subset_union_left⟩)
    obtain ⟨hxH,_,hx0⟩ := mem_filter.mp hc'
    exact disjoint_left.mp hdis (mem_union_right _ (mem_filter.mpr ⟨hx,hx0⟩)) hxH
  obtain ⟨B,hB,hne,hcard⟩ := small_union hd I C hmiss
  refine ⟨B,hB.trans (filter_subset _ _),hne,?_,B.biUnion C,hcard,?_⟩
  · exact disjoint_left.mpr fun H h h' => hh H h (mem_filter.mp (hB h')).2
  intro H hH x hx hxU hxY
  have hpos : 0 < degIn G T x := by
    by_contra! h
    exact hxY (mem_biUnion.mpr ⟨H,hH,mem_filter.mpr ⟨hx,hxU,by omega⟩⟩)
  have hdis := (mem_filter.mp (hB hH)).2
  exact hpos.trans_le (degIn_mono (fun _ h => mem_sdiff.mpr ⟨hT h,disjoint_left.mp hdis h⟩) _)

end BK9.Linear
