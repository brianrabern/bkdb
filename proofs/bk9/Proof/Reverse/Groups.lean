import Reverse.Labels

/-! Which cliques persist as fixed groups through the moves. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J P Q R E : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

def SameGroups (G : SimpleGraph V) (X Y : Finset (Finset V)) : Prop :=
  ∀ Q, Fixed G Q X ↔ Fixed G Q Y

omit [DecidableRel G.Adj] in
theorem SameGroups.refl (G : SimpleGraph V) (X : Finset (Finset V)) : SameGroups G X X :=
  fun _ => Iff.rfl

omit [DecidableRel G.Adj] in
theorem SameGroups.trans (h : SameGroups G X Y) (k : SameGroups G Y Z) :
    SameGroups G X Z := fun _ => (h _).trans (k _)

omit [DecidableRel G.Adj] in
theorem SameGroups.member (h : SameGroups G X Y) : Member G X x ↔ Member G Y x := by
  simp only [Member,h _]

omit [DecidableRel G.Adj] in
theorem SameGroups.touch (h : SameGroups G X Y) : Touch G X x ↔ Touch G Y x := by
  simp only [Touch,h.member]

omit [DecidableRel G.Adj] in
theorem fix_insert (ov : Overlap G) (c : G.IsNClique 6 Q) (h : y ∈ core G Q)
    (Z : Finset (Finset V)) :
    Fixed G R (insert (Q.erase y) Z) ↔ R = Q ∨ Fixed G R Z := by
  constructor
  · rintro ⟨r,x,t,p⟩
    rcases mem_insert.mp p with eq|m
    · left
      by_contra ne
      exact (ov.unique r (core_sub _ _ t)).mpr t
        ⟨R,Q,r,c,ne,erase_subset ..,eq ▸ erase_subset ..⟩
    exact .inr ⟨r,x,t,m⟩
  rintro (rfl|⟨r,x,t,p⟩)
  · exact ⟨c,y,h,mem_insert_self ..⟩
  exact ⟨r,x,t,mem_insert_of_mem p⟩

omit [DecidableRel G.Adj] in
theorem Member.cover (m : Member G X x) (n : Nodes G D X) (hx : x ∈ D) : x ∈ cut X := by
  obtain ⟨Q,⟨c,y,t,p⟩,xq⟩ := m
  obtain ⟨_,_,K,k,u,f⟩ := n _ p
  have h : Hit Q K := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Q.erase y).card by
      rw [(unique_minus c (core_sub _ _ t)).card_eq]; decide)
    exact fun d => disjoint_left.mp d (mem_erase.mp hz).2 (u hz)
  exact mem_biUnion.mpr ⟨Q.erase y,p,f Q c h (mem_inter.mpr ⟨xq,hx⟩)⟩

variable [Fintype V]

theorem Marked.same (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) (hz : z ∈ core G Q) :
    SameGroups G X (insert (Q.erase z) Z) := by
  intro R
  rw [a.marks,fix_insert ov a.whole.six (a.is_core s ov f),fix_insert ov a.whole.six hz]

theorem Member.detect (m : Member G X y) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (r : y ∈ removable G Dᶜ 3) :
    ∃ Q E Z, Marked G (insert y D) y X Q E Z := by
  obtain ⟨Q,q,yq⟩ := m
  exact ⟨Q,q.detect s g f q.1 (fun d => disjoint_left.mp d yq yq) yq r⟩

omit [DecidableRel G.Adj] in
theorem new_rem (h : y ∈ removable G (J.erase y)ᶜ 3)
    (hy : y ∈ J) (hz : z ∈ J) : z ∈ removable G (J.erase z)ᶜ 3 := by
  refine mem_removable.mpr ⟨mem_compl.mpr (notMem_erase _ _),?_⟩
  have eq (u : V) (hu : u ∈ J) : (J.erase u)ᶜ.erase u = Jᶜ := by
    ext v
    simp only [mem_erase,mem_compl]
    grind
  rw [eq z hz,← eq y hy]
  exact (mem_removable.mp h).2

theorem Ordinary.away (o : Ordinary G J y X E)
    (s : Stable G (J.erase y) X) (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (hz : z ∈ E) :
    Stable G (J.erase z) X ∧ z ∈ removable G (J.erase z)ᶜ 3 ∧ ¬ Member G X z := by
  obtain ⟨b,_,zero⟩ := o.options _ hz
  have r := new_rem h hy (o.menu.sub hz)
  refine ⟨s.stays b,r,?_⟩
  rintro ⟨Q,⟨c,u,t,p⟩,zq⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase u).card by
    rw [(unique_minus c (core_sub _ _ t)).card_eq]; decide)
  have xz := (mem_erase.mp ((b.marks.nodes _ p).1 hx)).1
  exact miss_of_deg zero _ (mem_biUnion.mpr ⟨_,p,hx⟩)
    (c.isClique zq (mem_erase.mp hx).2 xz.symm)

end BK9.Reverse
