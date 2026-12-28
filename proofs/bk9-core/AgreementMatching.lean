import AgreementCap

/-! Separate any matching at once, however many pairs there are. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G H M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X T : Finset V}

structure MatchingOn (M : SimpleGraph V) (R : Finset V) : Prop where
  unique : ∀ {u v w}, u ∈ R → v ∈ R → w ∈ R → M.Adj u v → M.Adj u w → v = w

namespace MatchingOn
variable (p : MatchingOn M R)
include p

omit [Fintype V] [DecidableRel H.Adj] in
theorem conn (tr : T ⊆ R) (sz : T.card = 3) (cl : CliqueOn (G ⊔ M) T) : ConnOn G T := by
  intro u m v n
  by_cases eq : u = v
  · subst v; exact .refl
  by_cases e : G.Adj u v
  · exact .single ⟨e,n⟩
  have a := (show G.Adj u v ∨ M.Adj u v from cl u m v n eq).resolve_left e
  obtain ⟨w,k,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair eq).trans_lt (show 2 < T.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at o
  have b : G.Adj u w := (show G.Adj u w ∨ M.Adj u w from cl u m w k (Ne.symm o.1)).resolve_right
    (fun g => o.2 (p.unique (tr m) (tr k) (tr n) g a))
  have d : G.Adj v w := (show G.Adj v w ∨ M.Adj v w from cl v n w k (Ne.symm o.2)).resolve_right
    (fun g => o.1 (p.unique (tr n) (tr k) (tr m) g a.symm))
  exact (.single ⟨b,k⟩ : Reach G T u w).tail ⟨d.symm,n⟩

omit [DecidableRel H.Adj] in
theorem noFive (h : Least G S) (sub : R ⊂ S) (xr : X ⊆ R) (le : H ≤ G ⊔ M)
    (sz : X.card = 5) (cl : CliqueOn H X) : False := by
  have s := xr.trans sub.1
  have conn {D} (a : D ⊆ X) (b : D.card = 3) (c : CliqueOn H D) :=
    p.conn (a.trans xr) b (fun i m j n d => le (c i m j n d))
  by_cases all : CliqueOn G X
  · exact h.noFive s sz all
  unfold CliqueOn at all
  push Not at all
  obtain ⟨x,m,y,n,d,no⟩ := all
  have xy := (show G.Adj x y ∨ M.Adj x y from le (cl _ m _ n d)).resolve_left no
  let D := (X.erase x).erase y
  have ds : D ⊆ X := (erase_subset ..).trans (erase_subset ..)
  have size : D.card = 3 := by
    unfold D; rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,n⟩),card_erase_of_mem m,sz]
  have cn := conn ds size (fun _ i _ j e => cl _ (ds i) _ (ds j) e)
  refine h.noOverlap ⟨ds.trans s,size,s m,s n,d,no,?_,?_⟩ cn
  · intro w k
    exact (show G.Adj x w ∨ M.Adj x w from le
      (cl _ m _ (ds k) (mem_erase.mp (mem_erase.mp k).2).1.symm)).resolve_right
        (fun g => (mem_erase.mp k).1 (p.unique (xr m) (xr (ds k)) (xr n) g xy))
  intro w k
  exact (show G.Adj y w ∨ M.Adj y w from le
    (cl _ n _ (ds k) (mem_erase.mp k).1.symm)).resolve_right
      (fun g => (mem_erase.mp (mem_erase.mp k).2).1 (p.unique (xr n) (xr (ds k)) (xr m) g xy.symm))
end MatchingOn

structure Repairs (G M : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) : Prop where
  unique : ∀ {u v w}, u ∈ R → v ∈ R → w ∈ R → M.Adj u v → M.Adj u w → v = w
  thin : ∀ {u v}, u ∈ R → v ∈ R → M.Adj u v → degIn G R u ≤ 3

namespace Repairs
variable (p : Repairs G M R) (h : Least G S) (sub : R ⊂ S)
  (xr : X ⊆ R) (le : H ≤ G ⊔ M)
include p

omit [Fintype V] [DecidableEq V] in
theorem matching : MatchingOn M R := ⟨p.unique⟩

include sub xr le

omit [Fintype V] in
theorem inheritance {i} (m : i ∈ X) :
    degIn H X i ≤ 4 ∨ anchors H X i ⊆ anchors G S i := by
  by_cases new : ∃ u ∈ X, M.Adj i u
  · obtain ⟨u,n,e⟩ := new
    have inc : anchors H X i ⊆ insert u (anchors G R i) := by
      intro v a
      obtain ⟨k,b⟩ := mem_anchors.mp a
      rcases (show G.Adj i v ∨ M.Adj i v from le b) with g|g
      · exact mem_insert_of_mem (mem_anchors.mpr ⟨xr k,g⟩)
      exact mem_insert.mpr (.inl (p.unique (xr m) (xr k) (xr n) g e))
    exact .inl ((card_le_card inc).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (p.thin (xr m) (xr n) e) 1)))
  right
  intro v a
  obtain ⟨k,b⟩ := mem_anchors.mp a
  exact mem_anchors.mpr ⟨sub.1 (xr k),(show G.Adj i v ∨ M.Adj i v from le b).resolve_right
    (fun g => new ⟨v,k,g⟩)⟩

omit [Fintype V] in
include h in
theorem lift {i} (hi : HighAt H X i) :
    HighAt G S i ∧ ∀ j ∈ X, H.Adj i j ↔ G.Adj i j := by
  have old := (p.inheritance sub xr le hi.1).resolve_left (by rw [hi.2]; decide)
  have m := sub.1 (xr hi.1)
  have eq := eq_of_subset_of_card_le old ((h.frame.cap _ m).trans hi.2.ge)
  refine ⟨⟨m,by unfold degIn; rw [← eq]; exact hi.2⟩,fun j n => ⟨fun e =>
    (mem_anchors.mp (old (mem_anchors.mpr ⟨n,e⟩))).2,fun e => ?_⟩⟩
  have a : j ∈ anchors G S i := mem_anchors.mpr ⟨sub.1 (xr n),e⟩
  rw [← eq] at a
  exact (mem_anchors.mp a).2

omit [Fintype V] in
include h in
theorem frame : Frame H X := by
  have high {i} (hi : HighAt H X i) := (p.lift h sub xr le hi).1
  have inc {i j} (hi : HighAt H X i) (m : j ∈ X) := (p.lift h sub xr le hi).2 j m
  constructor
  · intro i m
    rcases p.inheritance sub xr le m with a|b
    · omega
    exact (card_le_card b).trans (h.frame.cap i (sub.1 (xr m)))
  · intro i k u hi hk hu ne l r
    exact (inc hi hk.1).mpr (h.frame.cluster (high hi) (high hk) (high hu) ne
      ((inc hi hu.1).mp l) ((inc hk hu.1).mp r))
  intro Q hi sz cl z zm zo a am b bm l r
  exact h.frame.single (fun i m => high (hi i m)) sz
    (fun _ i _ k ne => (inc (hi _ i) (hi _ k).1).mp (cl _ i _ k ne)) z
    (sub.1 (xr zm)) zo a am b bm ((inc (hi _ am) zm).mp l.symm).symm
    ((inc (hi _ bm) zm).mp r.symm).symm

include h in
theorem exclude (ch : CriticalOn H X) : False := by
  have f := p.frame h sub xr le
  have s := xr.trans sub.1
  have ore := h.ih H X ((card_le_card xr).trans_lt (card_lt_card sub)) ch f
  have conn {D} (a : D ⊆ X) (b : D.card = 3) (c : CliqueOn H D) :=
    p.matching.conn (a.trans xr) b (fun i m j n d => le (c i m j n d))
  rcases ore.has_terminal f.cap f.covered with ⟨sz,cl⟩|⟨T,a,b,t,u,v⟩
  · exact p.matching.noFive h sub xr le sz cl
  have ts : T ⊆ X := t.low.trans (filter_subset ..)
  have l := (p.lift h sub xr le (show HighAt H X a from ⟨t.hx,u⟩)).2
  have r := (p.lift h sub xr le (show HighAt H X b from ⟨t.hy,v⟩)).2
  exact h.noOverlap ⟨ts.trans s,t.size,s t.hx,s t.hy,t.ne,
    fun e => t.missing ((l b t.hy).mpr e),fun i m => (l i (ts m)).mp (t.first _ m),
    fun i m => (r i (ts m)).mp (t.second _ m)⟩ (conn ts t.size t.clique)
end Repairs

theorem Least.simultaneous (h : Least G S) (sub : R ⊂ S) (p : Repairs G M R) :
    ColOn (G ⊔ M) R 4 := by
  classical
  by_contra bad
  obtain ⟨X,xr,H,le,ch,_⟩ := exists_criticalOn bad
  exact p.exclude h sub xr le ch

end BK9.V3.Agreement
