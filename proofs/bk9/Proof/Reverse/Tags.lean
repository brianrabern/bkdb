import Reverse.Groups

/-! Isolated triangles with no contact to a fixed group. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H Q R T : Finset V} {x y z : V} {X Y : Finset (Finset V)}

structure Tag (G : SimpleGraph V) (X : Finset (Finset V)) (H T : Finset V) : Prop where
  sub : T ⊆ H
  three : G.IsNClique 3 T
  free : ∀ v ∈ T, ¬ Member G X v
  clear : ∀ v ∈ T, ¬ Touch G X v
  closed : ∀ v ∈ T, ∀ w ∈ H, G.Adj v w → w ∈ T

structure Clean (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset (Finset V))
    (H Q : Finset V) : Prop extends Block G H Q where
  free : ∀ v ∈ Q, ¬ Member G X v

omit [DecidableRel G.Adj] in
theorem Tag.groups (a : Tag G X H T) (h : SameGroups G X Y) : Tag G Y H T :=
  ⟨a.sub,a.three,fun x hx m => a.free x hx (h.member.mpr m),
    fun x hx m => a.clear x hx (h.touch.mpr m),a.closed⟩

omit [DecidableRel G.Adj] in
theorem Tag.unique (a : Tag G X H T) (b : Tag G X H Q) (h : Hit T Q) : T = Q := by
  obtain ⟨v,hv,hq⟩ := not_disjoint_iff.mp h
  apply eq_of_subset_of_card_le _ (by rw [b.three.card_eq,a.three.card_eq])
  intro x hx
  by_cases e : v = x
  · exact e ▸ hq
  exact b.closed v hq x (a.sub hx) (a.three.isClique hv hx e)

omit [DecidableRel G.Adj] in
theorem Tag.erase (a : Tag G X H T) (n : y ∉ T) : Tag G X (H.erase y) T :=
  ⟨fun _ hx => mem_erase.mpr ⟨by grind,a.sub hx⟩,a.three,a.free,a.clear,
    fun v hv w hw => a.closed v hv w (mem_erase.mp hw).2⟩

theorem Tag.bound (a : Tag G X H T) (hx : x ∈ T) : degIn G H x ≤ 2 := by
  have h : anchors G H x ⊆ anchors G T x := fun v hv => mem_anchors.mpr
    ⟨a.closed _ hx _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2,(mem_anchors.mp hv).2⟩
  have k : degIn G H x ≤ degIn G T x := card_le_card h
  have := clique_deg a.three hx
  omega

variable [Fintype V]

theorem Tag.avoid (a : Tag G X Dᶜ T) (h : y ∈ removable G Dᶜ 3)
    (g : Minimum G) (s : Split G D) : y ∉ T := by
  intro t
  have := a.bound t
  have := s.degree g h
  omega

theorem Tag.complete (a : Tag G X (Dᶜ.erase y) T) (h : y ∈ removable G Dᶜ 3)
    (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7) (n : ¬ Tag G X Dᶜ T) :
    Clean G X Dᶜ (insert y T) := by
  have sub := a.sub.trans (erase_subset ..)
  have ex : ∃ v ∈ T, G.Adj y v := by
    by_contra! e
    refine n ⟨sub,a.three,a.free,a.clear,fun v hv w hw j => a.closed v hv w
      (mem_erase.mpr ⟨?_,hw⟩) j⟩
    rintro rfl
    exact e v hv j.symm
  obtain ⟨v,hv,e⟩ := ex
  have no : ¬ Member G X y := fun m => a.clear v hv ⟨y,m,e.symm⟩
  have d := (s.low g f h no).1
  have bad := s.split.1.not_three g
  have rv := low_propagates bad h d.le (sub hv) e
  have all : ∀ x ∈ T, x ∈ removable G Dᶜ 3 := by
    intro x hx
    by_cases ne : v = x
    · exact ne ▸ rv
    exact low_propagates bad rv (s.low g f rv (a.free _ hv)).1.le (sub hx)
      (a.three.isClique hv hx ne)
  have c : G.IsNClique 4 (insert y T) := by
    apply a.three.insert
    intro x hx
    by_contra m
    have u : anchors G Dᶜ x ⊆ anchors G (Dᶜ.erase y) x := by
      intro t ht
      obtain ⟨tH,tx⟩ := mem_anchors.mp ht
      exact mem_anchors.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact m tx.symm,tH⟩,tx⟩
    have l : degIn G Dᶜ x ≤ 2 := (card_le_card u).trans (a.bound hx)
    have := s.split.1.degree g (all x hx)
    omega
  refine ⟨⟨insert_subset (mem_removable.mp h).1 sub,c,?_⟩,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|t
    · exact d
    exact (s.low g f (all _ t) (a.free _ t)).1
  intro x hx
  rcases mem_insert.mp hx with rfl|t
  · exact no
  exact a.free _ t

theorem Clean.clear (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (hx : x ∈ Q) : ¬ Touch G X x := by
  rintro ⟨v,m,e⟩
  by_cases d : v ∈ D
  · have h := s.low g f (a.toBlock.rem s.split.1 g hx) (a.free _ hx)
    exact miss_of_deg h.2.1 _ (m.cover s.marks.nodes d) e
  exact a.free _ (a.closed hx (mem_compl.mpr d) e) m

theorem Clean.tag (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (hx : x ∈ Q) : Tag G X (Dᶜ.erase x) (Q.erase x) := by
  have t : G.IsNClique 3 (Q.erase x) := by
    refine ⟨fun _ h _ k => a.four.isClique (mem_erase.mp h).2 (mem_erase.mp k).2,?_⟩
    rw [card_erase_of_mem hx,a.four.card_eq]
  exact ⟨erase_subset_erase _ a.sub,t,fun _ h => a.free _ (mem_erase.mp h).2,
    fun _ h => a.clear s g f (mem_erase.mp h).2,
    fun _ h _ k e => mem_erase.mpr ⟨(mem_erase.mp k).1,a.closed (mem_erase.mp h).2
      (mem_erase.mp k).2 e⟩⟩

omit [Fintype V] in
theorem Block.contains (a : Block G H Q) (h : y ∈ removable G H 3) : y ∈ Q := by
  by_contra n
  have u : Q ⊆ H.erase y := fun _ hx => mem_erase.mpr ⟨by grind,a.sub hx⟩
  obtain ⟨c,hc,ha⟩ := (mem_removable.mp h).2
  have r : Set.MapsTo c Q (range 3) := fun _ h => mem_range.mpr (hc _ (u h))
  have i : Set.InjOn c Q := by
    intro w h v k eq
    by_contra ne
    exact ha _ (u h) _ (u k) (a.four.isClique h k ne) eq
  have := card_le_card_of_injOn c r i
  rw [a.four.card_eq,card_range] at this
  omega

end BK9.Reverse
