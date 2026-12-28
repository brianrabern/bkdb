import AgreementZones

/-! The two sets can be chosen as whole components of the original lows
with the terminals removed. They have no contact at all with the deletion. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U Q : Finset V} {t x y z : V} {c : V → ℕ}

structure Branch (G : SimpleGraph V) [DecidableRel G.Adj] (S R D : Finset V)
    (x y z : V) : Prop where
  nonempty : D.Nonempty
  low : D ⊆ lowPart G 4 S
  cn : ConnOn G D
  out : ∀ i ∈ D, i ∉ ({x,y,z} : Finset V)
  remote : ∀ i ∈ D, ∀ j ∈ S, G.Adj i j → j ∈ R
  closed : ∀ i ∈ D, ∀ j ∈ lowPart G 4 S, j ∉ ({x,y,z} : Finset V) → G.Adj i j → j ∈ D

theorem District.branch (p : District G R (interior G R S x y z) D)
    (s : R ⊆ S) (full : ∀ i ∈ D, degIn G R i = 4) : Branch G S R D x y z := by
  have low : D ⊆ lowPart G 4 S := by
    intro i m
    have a := mem_filter.mp (mem_sdiff.mp (p.2.inside m)).1
    exact mem_filter.mpr ⟨s a.1,a.2.antisymm ((full i m).ge.trans (degIn_mono s i))⟩
  have all (i) (m : i ∈ D) (j) (n : j ∈ S) (e : G.Adj i j) : j ∈ R := by
    have inc : anchors G R i ⊆ anchors G S i :=
      fun _ a => mem_anchors.mpr ⟨s (mem_anchors.mp a).1,(mem_anchors.mp a).2⟩
    have eq := eq_of_subset_of_card_le inc ((mem_filter.mp (low m)).2.le.trans (full i m).ge)
    have k := mem_anchors.mpr (show j ∈ S ∧ G.Adj i j from ⟨n,e⟩)
    rw [← eq] at k
    exact (mem_anchors.mp k).1
  refine ⟨?_,low,p.2.cn,fun _ m => (mem_sdiff.mp (p.2.inside m)).2,all,?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp p.1
    exact ⟨i,Reopen.Door.Clear.Tri.inRegion.mpr .refl⟩
  intro i m j n o e
  obtain ⟨js,d⟩ := mem_filter.mp n
  exact p.2.closed i m j (mem_sdiff.mpr ⟨mem_filter.mpr ⟨all i m j js e,d.le⟩,o⟩) e

def ReachesThree (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x y z : V) :=
  0 < degIn G D x ∧ 0 < degIn G D y ∧ 0 < degIn G D z

theorem Least.branches (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (ay : ForcedPair G R x y) (az : ForcedPair G R x z) (diff : y ≠ z)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (dz : degIn G R z < degIn G S z) (hc : FourOn G R c) :
    ∃ b < 4, b ≠ c x ∧ ∃ D U, Branch G S R D x y z ∧ Branch G S R U x y z ∧
      Apart G R D U ∧ Spans G R (interior G R S x y z) D U c (Equiv.swap (c x) b) (zone G x y) ∧
      ¬ (ReachesThree G D x y z ∧ ReachesThree G U x y z) := by
  obtain ⟨b,m,d,D,U,p,q,a,l,r,g⟩ := h.span sub.1 Subset.rfl sub hx hy ay az diff dx dy dz hc
  have first := p.branch sub.1 l
  have second := q.branch sub.1 r
  refine ⟨b,m,d,D,U,first,second,a,g,?_⟩
  rintro ⟨⟨i,j,k⟩,u,v,w⟩
  have out {s} (n : s ∈ ({x,y,z} : Finset V)) : s ∉ D ∪ U :=
    fun t => (mem_union.mp t).elim (fun t => first.out s t n) (fun t => second.out s t n)
  exact h.intersection sub ay az diff (by rw [hx.2]; omega) (by rw [hy.2]; omega) dz
    a (out (by simp)) (out (by simp)) (out (by simp)) first.cn second.cn i j k u v w

theorem Fan.branches (f : Fan G S Q t) (h : Least G S) (hc : FourOn G (S \ Q) c) :
    ∃ x ∈ mates G S Q t, ∃ y ∈ mates G S Q t, ∃ z ∈ mates G S Q t,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ HighAt G S x ∧ HighAt G S y ∧
    ∃ b < 4, b ≠ c x ∧ ∃ D U, Branch G S (S \ Q) D x y z ∧ Branch G S (S \ Q) U x y z ∧
      Apart G (S \ Q) D U ∧ Spans G (S \ Q) (interior G (S \ Q) S x y z) D U c
        (Equiv.swap (c x) b) (zone G x y) ∧
      ¬ (ReachesThree G D x y z ∧ ReachesThree G U x y z) := by
  obtain ⟨x,m,y,n,d,hx,hy⟩ := f.highPair h
  obtain ⟨z,k,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair d).trans_lt (lt_of_lt_of_le (by decide : 2 < 3) (f.many h)))
  simp only [mem_insert,mem_singleton,not_or] at o
  have sub := sdiff_ssubset f.sub (card_pos.mp (by rw [f.size]; decide))
  have loss {i} (a : i ∈ mates G S Q t) : degIn G (S \ Q) i < degIn G S i := by
    have sum := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) i
    rw [union_sdiff_of_subset f.sub,f.once h a] at sum
    omega
  exact ⟨x,m,y,n,z,k,d,Ne.symm o.1,Ne.symm o.2,hx,hy,h.branches sub hx hy (f.agree h m n d)
    (f.agree h m k (Ne.symm o.1)) (Ne.symm o.2) (by have := loss m; rw [hx.2] at this; omega)
    (by have := loss n; rw [hy.2] at this; omega) (loss k) hc⟩

end BK9.V3.Agreement
