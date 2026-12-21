import Seven.Support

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

/-! The designation is a removable vertex. Whenever there is an isolated
ordinary four-clique the designation must be permitted there. -/
open Finset
namespace BK9.Reverse
open K6Free

structure Board (V : Type) where
  D : Finset V
  X : Finset (Finset V)
  y : V
  deriving Fintype

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T : Finset V} {x y z : V} {X : Finset (Finset V)} {b : Board V}

def Board.H (b : Board V) := b.Dᶜ
def Board.U (b : Board V) := b.H.erase b.y

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) (y : V) : Prop where
  stable : Stable G D X
  rem : y ∈ removable G Dᶜ 3
  use : ∀ Q, Clean G X Dᶜ Q → Permitted G univ Q y

def Valid (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  Focus G b.D b.X b.y

theorem Clean.eq (a : Clean G X Dᶜ Q) (b : Clean G X Dᶜ R)
    (r : y ∈ removable G Dᶜ 3) : Q = R := by
  rw [← a.toBlock.mark_eq (a.toBlock.contains r),← b.toBlock.mark_eq (b.toBlock.contains r)]

theorem Clean.exists_focus (a : Clean G X Dᶜ Q) (s : Stable G D X)
    (g : Minimum G) (p : Permitted G univ Q y) : Focus G D X y := by
  have r := a.toBlock.rem s.split.1 g p.1
  exact ⟨s,r,fun _ b => a.eq b r ▸ p⟩

theorem Stable.focus (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7) :
    ∃ y, Focus G D X y := by
  by_cases n : ∃ Q, Clean G X Dᶜ Q
  · obtain ⟨Q,a⟩ := n
    have u := a.toBlock.active s g f a.free
    obtain ⟨y,_,p⟩ := u.release3 g Subset.rfl (by rw [a.four.card_eq]; decide)
    exact ⟨y,a.exists_focus s g p⟩
  obtain ⟨y,h⟩ := s.split.1.2
  exact ⟨y,s,h,fun _ a => False.elim (n ⟨_,a⟩)⟩

theorem Member.focus (a : Member G X y) (s : Stable G D X) (r : y ∈ removable G Dᶜ 3) :
    Focus G D X y :=
  ⟨s,r,fun _ b => False.elim (b.free y (b.toBlock.contains r) a)⟩

theorem Focus.choices (a : Focus G D X y) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (m : Member G X z ∨ Touch G X z) :
    (∀ T, Tag G X (Dᶜ.erase y) T ↔ Tag G X (Dᶜ.erase z) T) ∧ Focus G D X z := by
  have n : ∀ Q, ¬ Clean G X Dᶜ Q := by
    intro Q q
    have t := q.toBlock.contains r
    exact m.elim (q.free _ t) (q.clear a.stable g f t)
  refine ⟨fun T => ?_,a.stable,r,fun Q q => False.elim (n Q q)⟩
  have eq (v : V) (h : v ∈ removable G Dᶜ 3) :
      Tag G X (Dᶜ.erase v) T ↔ Tag G X Dᶜ T := by
    constructor
    · intro t
      by_contra k
      exact n _ (t.complete h a.stable g f k)
    exact fun t => t.erase (t.avoid h g a.stable.split.1)
  exact (eq y a.rem).trans (eq z r).symm

noncomputable def tags (G : SimpleGraph V) (X : Finset (Finset V)) (H : Finset V) := by
  classical
  exact (univ : Finset (Finset V)).filter (Tag G X H)

omit [DecidableRel G.Adj] in
theorem mem_tags : T ∈ tags G X D ↔ Tag G X D T := by
  classical
  simp [tags]

theorem Clean.tag_set (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (h : y ∈ Q) :
    tags G X (Dᶜ.erase y) = insert (Q.erase y) (tags G X Dᶜ) := by
  ext T
  rw [mem_insert,mem_tags,mem_tags]
  constructor
  · intro t
    by_cases n : Tag G X Dᶜ T
    · exact .inr n
    have r := a.toBlock.rem s.split.1 g h
    have e := (t.complete r s g f n).eq a r
    have u : y ∉ T := fun m => (mem_erase.mp (t.sub m)).1 rfl
    exact .inl (by rw [← e,erase_insert u])
  rintro (rfl|k)
  · exact a.tag s g f h
  exact k.erase (k.avoid (a.toBlock.rem s.split.1 g h) g s.split.1)

theorem Clean.fresh (a : Clean G X Dᶜ Q) (_h : y ∈ Q) : Q.erase y ∉ tags G X Dᶜ := by
  intro t
  have m := mem_tags.mp t
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [m.three.card_eq]; decide)
  have := m.bound hx
  have := a.tight _ (mem_erase.mp hx).2
  omega

end BK9.Reverse

/-! Unused triangles have weight |V| + 1. Once used, a triangle has a
well-defined support. Its weight can only decrease upon a new use. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S T W D R : Finset V} {x y z : V} {X : Finset (Finset V)} {b c d : Board V}

noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ := by
  classical
  exact if h : ∃ S, Label G T S then h.choose.card else Fintype.card V + 1

theorem Label.weight_eq (g : Minimum G) (l : Label G T S) : weight G T = S.card := by
  classical
  have h : ∃ S, Label G T S := ⟨_,l⟩
  rw [weight,dite_eq_left h,h.choose_spec.unique l g]

theorem Active.weight_le (a : Active G Q) (g : Minimum G) (h : T ⊆ Q) :
    (roof G Q).card ≤ weight G T ∧ (weight G T ≤ (roof G Q).card → Label G T (roof G Q)) := by
  classical
  by_cases n : ∃ S, Label G T S
  · obtain ⟨S,l⟩ := n
    have s := l.limits g a h
    rw [l.weight_eq g]
    exact ⟨card_le_card s,fun d => eq_of_subset_of_card_le s d ▸ l⟩
  rw [weight,dite_eq_right n]
  have := card_le_univ (roof G Q)
  omega

def Present (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (S : Finset V) :=
  ∃ T ∈ tags G b.X b.U, Label G T S

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  ∑ T ∈ tags G b.X b.U, weight G T

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Prop where
  focus : Focus G b.D b.X b.y
  least : ∀ c, Valid G c → total G b ≤ total G c

structure Align (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) : Prop where
  groups : SameGroups G b.X c.X
  labels : ∀ S, Present G b S ↔ Present G c S

theorem Align.refl (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Align G b b :=
  ⟨SameGroups.refl _ _,fun _ => Iff.rfl⟩

theorem Align.trans (a : Align G b c) (e : Align G c d) : Align G b d :=
  ⟨a.groups.trans e.groups,fun S => (a.labels S).trans (e.labels S)⟩

theorem Minimum.ready (g : Minimum G) (f : G.CliqueFree 7) : ∃ b, Ready G b := by
  classical
  obtain ⟨D,X,s⟩ := g.stable
  obtain ⟨y,r⟩ := s.focus g f
  let A := univ.filter (Valid G)
  have t : Board.mk D X y ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
  obtain ⟨b,h,m⟩ := exists_min_image A (total G) ⟨_,t⟩
  exact ⟨b,(mem_filter.mp h).2,fun c v => m c (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

theorem Ready.equal (a : Ready G b) (v : Valid G c) (e : total G b = total G c) :
    Ready G c :=
  ⟨v,fun x h => e ▸ a.least x h⟩

theorem Ready.transfer (a : Ready G b) (v : Valid G c)
    (s : SameGroups G b.X c.X) (e : tags G b.X b.U = tags G c.X c.U) :
    Ready G c ∧ Align G b c := by
  refine ⟨a.equal v (by unfold total; rw [e]),s,fun T => ?_⟩
  unfold Present
  rw [e]

theorem Ready.change (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G b.H 3) (t : Member G b.X z ∨ Touch G b.X z) :
    Ready G ⟨b.D,b.X,z⟩ ∧ Align G b ⟨b.D,b.X,z⟩ := by
  obtain ⟨e,w⟩ := a.focus.choices g f r t
  refine a.transfer w (SameGroups.refl _ _) ?_
  ext T
  rw [mem_tags,mem_tags]
  exact e T

theorem Ready.off (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (s : Stable G D b.X) (r : z ∈ removable G Dᶜ 3) (m : b.U = Dᶜ.erase z)
    (q : Clean G b.X Dᶜ Q) (h : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Ready G ⟨D,b.X,x⟩ ∧ Align G b ⟨D,b.X,x⟩ := by
  have c := q.toBlock.active s g f q.free
  have zq := q.toBlock.contains r
  have yq := h.1
  have v : Valid G ⟨D,b.X,x⟩ := q.exists_focus s g h
  have w : Label G (Q.erase x) (roof G Q) := ⟨Q,x,c,h,rfl,rfl⟩
  let n := ∑ T ∈ tags G b.X Dᶜ, weight G T
  have old : total G b = weight G (Q.erase z) + n := by
    rw [total,m,q.tag_set s g f zq,sum_insert (q.fresh zq)]
  have new : total G ⟨D,b.X,x⟩ = (roof G Q).card + n := by
    change (∑ T ∈ tags G b.X (Dᶜ.erase x), weight G T) = _
    rw [q.tag_set s g f yq,sum_insert (q.fresh yq),w.weight_eq g]
  have l := a.least _ v
  obtain ⟨le,rw'⟩ := c.weight_le g (erase_subset z Q)
  have u := rw' (by omega)
  refine ⟨u,a.equal v (by omega),SameGroups.refl _ _,fun S => ?_⟩
  change (∃ T ∈ tags G b.X b.U, Label G T S) ↔
    (∃ T ∈ tags G b.X (Dᶜ.erase x), Label G T S)
  rw [m,q.tag_set s g f zq,q.tag_set s g f yq]
  simp only [exists_mem_insert]
  exact or_congr ⟨fun t => u.unique t g ▸ w,fun t => w.unique t g ▸ u⟩ Iff.rfl

end BK9.Reverse

/-! Reachability from one reference state. The order used below is the
least number of steps to an entrance. No covering walk is necessary. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Step (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) (y z : V) : Prop where
  target : Ready G c
  agree : Align G b c
  fromH : y ∈ removable G b.H 3
  toH : z ∈ removable G c.H 3
  same : b.H.erase y = c.H.erase z
  kind : Member G b.X y ↔ Member G c.X z

inductive Walk (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) :
    ℕ → Board V → Prop
  | start (r : Ready G a) : Walk G a 0 a
  | next {n b c y z} (w : Walk G a n b) (s : Step G b c y z) : Walk G a (n+1) c

def Reaches (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) :=
  ∃ i, Walk G a i b

theorem Walk.ready (w : Walk G a i b) : Ready G b := by
  cases w with
  | start r => exact r
  | next _ s => exact s.target

theorem Walk.agree (w : Walk G a i b) : Align G a b := by
  induction w with
  | start => exact Align.refl ..
  | next _ s ih => exact ih.trans s.agree

theorem Reaches.agree (w : Reaches G a b) : Align G a b := w.choose_spec.agree
theorem Reaches.ready (w : Reaches G a b) : Ready G b := w.choose_spec.ready
theorem Reaches.step (w : Reaches G a b) (s : Step G b c y z) : Reaches G a c :=
  ⟨_,Walk.next w.choose_spec s⟩

theorem Step.old (s : Step G b c y z) (h : x ∈ b.H) (n : x ≠ y) : x ∈ c.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [s.same] at u
  exact (mem_erase.mp u).2

theorem Step.new (s : Step G b c y z) (h : x ∈ c.H) (n : x ≠ z) : x ∈ b.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [← s.same] at u
  exact (mem_erase.mp u).2

omit [DecidableRel G.Adj] in
theorem dual (h : y ∈ J) : (J.erase y)ᶜ.erase y = Jᶜ := by
  ext v
  simp only [mem_erase,mem_compl]
  grind

omit [DecidableRel G.Adj] in
theorem Board.outside (m : y ∈ removable G b.H 3) :
    (insert y b.D).erase y = b.D :=
  erase_insert (mem_compl.mp (mem_removable.mp m).1)

omit [DecidableRel G.Adj] in
theorem Board.opened (m : y ∈ removable G b.H 3) :
    b.H.erase y = (insert y b.D)ᶜ := by
  rw [← dual (mem_insert_self y b.D),Board.outside m]
  rfl

theorem Ready.repoint (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y ∨ Touch G b.X y) :
    Step G b ⟨b.D,b.X,y⟩ y y := by
  obtain ⟨n,k⟩ := r.change g f m h
  exact ⟨n,k,m,m,rfl,Iff.rfl⟩

theorem Ready.marked (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y) :
    ∃ Q E, Fixed G Q b.X ∧ E ⊆ Q ∧ y ∈ E ∧ 2 ≤ E.card ∧
      ∀ z ∈ E, ∃ c, Step G b c y z := by
  obtain ⟨r',k⟩ := r.change g f m (.inl h)
  let J := insert y b.D
  have sy : J.erase y = b.D := Board.outside m
  have hy : y ∈ J := mem_insert_self ..
  have v : y ∈ removable G (J.erase y)ᶜ 3 := by rw [sy]; exact m
  have s := r.focus.stable
  have t : Stable G (J.erase y) b.X := by rw [sy]; exact s
  obtain ⟨Q,E,Z,u⟩ := h.detect s g f m
  have ov := g.overlap f
  obtain ⟨iy,l,_,o⟩ := u.release t g f v
  refine ⟨Q,E ∩ core G Q,u.fixed t ov f,inter_subset_left.trans u.sub,iy,l,fun z hz => ?_⟩
  let Y := insert (Q.erase z) Z
  let c : Board V := ⟨J.erase z,Y,z⟩
  have zq := u.sub (mem_inter.mp hz).1
  have zj := u.whole.sub zq
  have no := new_rem v hy zj
  have e : SameGroups G b.X Y := u.same t ov f (mem_inter.mp hz).2
  have mem : Member G Y z := ⟨Q,(e _).mp (u.fixed t ov f),zq⟩
  have ok : Valid G c := mem.focus (o z hz) no
  have ueq : b.H.erase y = c.H.erase z :=
    (Board.opened m).trans (dual zj).symm
  have e' : tags G b.X (b.H.erase y) = tags G c.X c.U := by
    change _ = tags G Y (c.H.erase z)
    rw [ueq]
    ext T
    rw [mem_tags,mem_tags]
    exact ⟨fun t => t.groups e,fun t => t.groups (fun Q => (e Q).symm)⟩
  obtain ⟨w,al⟩ := r'.transfer ok e e'
  exact ⟨c,w,k.trans al,m,no,ueq,iff_of_true h mem⟩

end BK9.Reverse

/-! The ordinary moves are all available, including a change of designation
at a newly formed clean four-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Board.J (b : Board V) := insert b.y b.D

structure Play (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (E : Finset V)
    : Prop where
  ready : Ready G b
  free : ¬ Member G b.X b.y
  opt : Ordinary G b.J b.y b.X E

theorem Ready.play (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (o : ¬ Member G b.X b.y) : ∃ E, Play G b E := by
  obtain ⟨E,m⟩ := r.focus.stable.ordinary g f r.focus.rem o
  exact ⟨E,r,o,m⟩

theorem Play.arrival (p : Play G b E) (h : z ∈ E) :
    Stable G (b.J.erase z) b.X ∧ z ∈ removable G (b.J.erase z)ᶜ 3 ∧
    ¬ Member G b.X z ∧ b.U = (b.J.erase z)ᶜ.erase z := by
  have m := p.ready.focus.rem
  have t : b.J.erase b.y = b.D := Board.outside (b := b) m
  obtain ⟨s,r,o⟩ := p.opt.away (by rw [t]; exact p.ready.focus.stable)
    (mem_insert_self ..) (by rw [t]; exact m) h
  exact ⟨s,r,o,(Board.opened (b := b) m).trans (dual (p.opt.menu.sub h)).symm⟩

theorem Play.release (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (q : Clean G b.X (b.J.erase z)ᶜ Q)
    (u : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  obtain ⟨l,k,e⟩ := p.ready.off g f s r m q u
  exact ⟨l,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.enter (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) : ∃ x, Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  by_cases n : ∃ Q, Clean G b.X (b.J.erase z)ᶜ Q
  · obtain ⟨Q,q⟩ := n
    have a := q.toBlock.active s g f q.free
    obtain ⟨x,_,u⟩ := a.release3 g Subset.rfl (by rw [q.four.card_eq]; decide)
    exact ⟨x,(p.release g f h q u).2⟩
  have v : Valid G ⟨b.J.erase z,b.X,z⟩ :=
    ⟨s,r,fun _ q => False.elim (n ⟨_,q⟩)⟩
  obtain ⟨k,e⟩ := p.ready.transfer v (SameGroups.refl _ _) (congrArg (tags G b.X) m)
  exact ⟨z,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.contact (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (m : Member G b.X x) (e : G.Adj z x) :
    x ∈ removable G (b.J.erase z)ᶜ 3 := by
  obtain ⟨s,r,o,_⟩ := p.arrival h
  have t := s.low g f r o
  have u : x ∈ (b.J.erase z)ᶜ :=
    mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

theorem Stable.contacts (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (o : ¬ Member G X z)
    (m : Member G X x) (e : G.Adj z x) : x ∈ removable G Dᶜ 3 := by
  have t := s.low g f r o
  have u : x ∈ Dᶜ := mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

end BK9.Reverse
