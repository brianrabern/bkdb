import Reverse.Supply

/-! Local comparison of A-089's two choices at the unique six-clique.
Instead of a second optimisation kernel, use the score on J including
the six-clique. It differs from twice B in the note by a constant ten. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P L J : Finset V} {X Y Z : Finset (Finset V)} {r x : V}

def Hit (Q P : Finset V) : Prop := ¬ Disjoint Q P

/-- Only the intersection consequence of A-045 needed for comparing scores. -/
def Parts (G : SimpleGraph V) : Prop :=
  ∀ A B C, G.IsNClique 6 A → G.IsNClique 6 B → G.IsNClique 6 C →
    Hit A B → Hit B C → Hit A C

theorem even_edges (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    e2 G Q % 2 = 0 := by
  induction Q using Finset.induction_on with
  | empty => simp [e2]
  | @insert v T hn ih => rw [e2_insert hn]; omega

theorem even_score (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (X : Finset (Finset V)) :
    score G Q X % 2 = 0 := by
  unfold score
  have := even_edges G (keep Q X)
  omega

omit [DecidableRel G.Adj] in
theorem unique_minus (a : G.IsNClique 6 Q) (hr : r ∈ Q) : G.IsNClique 5 (Q.erase r) := by
  refine ⟨fun _ h _ g => a.isClique (mem_erase.mp h).2 (mem_erase.mp g).2,?_⟩
  have := card_erase_add_one hr
  have := a.card_eq
  omega

structure Whole (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop
    extends UniqueSix G J Q where
  parts : Parts G
  trace : ∀ K, G.IsNClique 6 K → Hit K Q → K ∩ J ⊆ Q

namespace Whole

theorem own (a : Whole G J Q) (hr : r ∈ Q) : Node G (J.erase r) (Q.erase r) := by
  refine ⟨erase_subset_erase _ a.sub,unique_minus a.six hr,Q,a.six,erase_subset ..,?_⟩
  intro L hL h v hv
  obtain ⟨hl,he⟩ := mem_inter.mp hv
  exact mem_erase.mpr ⟨(mem_erase.mp he).1,a.trace _ hL h
    (mem_inter.mpr ⟨hl,(mem_erase.mp he).2⟩)⟩

theorem lift (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G (J \ Q) P) : Node G L P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  refine ⟨p.trans s,h5,K,k,i,fun R c d v hv => ?_⟩
  obtain ⟨b,hb⟩ := mem_inter.mp hv
  apply u _ c d
  refine mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨t hb,?_⟩⟩
  intro vq
  have j : Hit K Q := a.parts K R Q k c a.six
    (fun he => d he.symm) (fun he => disjoint_left.mp he b vq)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < P.card from by rw [h5.card_eq]; decide)
  exact (mem_sdiff.mp (p hw)).2
    (a.trace _ k j (mem_inter.mpr ⟨i hw,(mem_sdiff.mp (p hw)).1⟩))

theorem off (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G L P) (ne : L ∩ Q ≠ P) : Node G (J \ Q) P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  have hd : Disjoint K Q := by
    by_contra hh
    apply ne
    apply Subset.antisymm
    · rw [inter_comm]; exact u Q a.six (fun h => hh h.symm)
    · exact subset_inter p ((subset_inter i (p.trans t)).trans (a.trace K k hh))
  refine ⟨fun v hv => mem_sdiff.mpr ⟨t (p hv),disjoint_left.mp hd (i hv)⟩,
    h5,K,k,i,fun R c d => ?_⟩
  exact (inter_subset_inter Subset.rfl s).trans (u R c d)

theorem at_full (a : Whole G J Q) : Nodes G J X ↔ Nodes G (J \ Q) X := by
  constructor
  · intro n P hp
    apply a.off sdiff_subset Subset.rfl (n P hp)
    rw [inter_eq_right.mpr a.sub]
    intro eq
    have h := (n P hp).2.1.card_eq
    rw [← eq,a.six.card_eq] at h
    contradiction
  · exact fun n P hp => a.lift sdiff_subset Subset.rfl (n P hp)

theorem subErase (hr : r ∈ Q) : J \ Q ⊆ J.erase r := by
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hv).2 hr,(mem_sdiff.mp hv).1⟩

theorem at_erase (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) X)
    (hne : Q.erase r ∉ X) : Nodes G (J \ Q) X := by
  intro P hp
  apply a.off (subErase hr) (erase_subset ..) (n _ hp)
  have eq : J.erase r ∩ Q = Q.erase r := by ext; simp; have := a.sub; grind
  rw [eq]
  rintro rfl
  exact hne hp

theorem extend (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) X :=
  fun P h => a.lift (subErase hr) (erase_subset ..) (n P h)

theorem fresh (hr : r ∈ Q) (n : Nodes G (J \ Q) X) (a : Whole G J Q) :
    Q.erase r ∉ X := by
  intro hm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase r).card by
    rw [(unique_minus a.six hr).card_eq]; decide)
  exact (mem_sdiff.mp ((n _ hm).1 hv)).2 (mem_erase.mp hv).2

theorem add (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) (insert (Q.erase r) X) := by
  intro P h
  rcases mem_insert.mp h with rfl | hp
  · exact a.own hr
  exact a.extend hr n P hp

theorem deleted (J Q : Finset V) (r : V) (X : Finset (Finset V)) (hr : r ∈ Q) :
    keep (J.erase r) (insert (Q.erase r) X) = keep (J \ Q) X := by
  ext v
  simp only [keep,cut,biUnion_insert,id,mem_sdiff,mem_erase,mem_union]
  grind

theorem deleteScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) (insert (Q.erase r) X) = score G (J \ Q) X + 24 := by
  unfold score
  rw [deleted _ _ _ _ hr,card_insert_of_notMem (a.fresh hr n)]
  omega

theorem kept (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    keep J X = Q ∪ keep (J \ Q) X := by
  ext v
  have := a.sub
  have := n.sub
  simp only [keep,mem_union,mem_sdiff]
  grind

theorem fullScore (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    score G J X = score G (J \ Q) X + 30 + 2 * links G Q (keep (J \ Q) X) := by
  have e : e2 G Q = 30 := by
    calc
      _ = ∑ _v ∈ Q, 5 := sum_congr rfl fun v h => by have := clique_deg a.six h; omega
      _ = _ := by simp [a.six.card_eq]
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  unfold score
  rw [a.kept n,edges_join G dj,e]
  omega

theorem retainScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) X + 10 + 2 * degIn G (keep (J \ Q) X) r = score G J X := by
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  have h : r ∈ keep J X := by rw [a.kept n]; exact mem_union_left _ hr
  have e := e2_erase (G := G) h
  have eq : (keep J X).erase r = keep (J.erase r) X := by ext; simp [keep,and_assoc]
  rw [eq,show degIn G (keep J X) r = 5 + degIn G (keep (J \ Q) X) r by
    rw [a.kept n,degIn_union dj]; have := clique_deg a.six hr; omega] at e
  unfold score
  omega

end Whole
end BK9.Reverse
