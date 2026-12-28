import AgreementIsolation

/-! A third connected set away from the first two links. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T C : Finset V} {F : Finset (Finset V)} {x y z : V}

namespace Bundle
variable (p : Bundle G R T F x y)
include p
omit [Fintype V] in
theorem append (s : C ⊆ Common.off R T x y) (cn : ConnOn G C)
    (low : ∀ i ∈ C, degIn G R i ≤ 4) (cx : degIn G C x = 1) (cy : degIn G C y = 1)
    (apart : ∀ i ∈ C, ∀ j ∈ T, ¬ G.Adj i j) :
    C ∉ F ∧ Bundle G R (T ∪ C) (insert C F) x y := by
  have base : C ⊆ R \ T := s.trans sdiff_subset
  have no {i} (m : i ∈ C) := (mem_sdiff.mp (base m)).2
  have d {A} (n : A ∈ F) : Disjoint C A := disjoint_left.mpr fun _ m k =>
    no m ((p.piece _ n).inside k)
  have sub := union_subset p.sub (base.trans sdiff_subset)
  have xo : x ∉ C := fun m => (mem_sdiff.mp (s m)).2 (by simp)
  have yo : y ∉ C := fun m => (mem_sdiff.mp (s m)).2 (by simp)
  obtain ⟨i,m,_⟩ := degIn_pos_iff.mp (show 0 < degIn G C x by omega)
  refine ⟨fun h => disjoint_left.mp (d h) m m,
    sub,mem_sdiff.mpr ⟨(mem_sdiff.mp p.mx).1,by simp [xo,(mem_sdiff.mp p.mx).2]⟩,
    mem_sdiff.mpr ⟨(mem_sdiff.mp p.my).1,by simp [yo,(mem_sdiff.mp p.my).2]⟩,
    p.sep,p.miss,?_,?_,?_,?_,?_⟩
  · intro j n
    rcases mem_union.mp n with l|l
    · obtain ⟨A,k,t⟩ := p.cover _ l
      exact ⟨A,mem_insert_of_mem k,t⟩
    exact ⟨C,mem_insert_self ..,l⟩
  · intro A a B b ne
    rcases mem_insert.mp a with rfl|u <;> rcases mem_insert.mp b with rfl|v
    · exact (ne rfl).elim
    · exact d v
    · exact (d u).symm
    exact p.dis u v ne
  · intro A n
    rcases mem_insert.mp n with rfl|t
    · exact ⟨sub,subset_union_right,cn,fun a l b k e =>
        (mem_union.mp k).resolve_left (fun u => apart a l b u e),low⟩
    have q := p.piece A t
    exact ⟨sub,q.inside.trans subset_union_left,q.cn,fun a l b k e =>
      q.closed a l b ((mem_union.mp k).resolve_right (fun u => apart b u a (q.inside l) e.symm)) e,q.low⟩
  · simp only [forall_mem_insert]; exact ⟨cx,p.first⟩
  simp only [forall_mem_insert]; exact ⟨cy,p.second⟩

theorem noFurther (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (size : F.card = 2) (tl : T ⊆ lowPart G 4 S)
    (s : C ⊆ Common.off R T x y) (cn : ConnOn G C) (low : C ⊆ lowPart G 4 S)
    (cx : 0 < degIn G C x) (cy : 0 < degIn G C y)
    (apart : ∀ i ∈ C, ∀ j ∈ T, ¬ G.Adj i j) : False := by
  obtain ⟨D,t,c,l,r⟩ := trim cn cx cy
  obtain ⟨o,b⟩ := p.append (t.trans s) c
    (fun i m => (degIn_mono sub.1 i).trans (mem_filter.mp (low (t m))).2.le)
    l r (fun i m => apart i (t m))
  have cap := b.atMostTwo h sub hx hy dx dy (union_subset tl (t.trans low)) a
  rw [card_insert_of_notMem o,size] at cap
  omega
end Bundle
end BK9.V3.Agreement
