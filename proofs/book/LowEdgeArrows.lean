import ArrowPairs
import TwoTails

/-! # Paying for a low edge with two tails

Use the two tails together to repeat a colour in one row. Alternatively
two inequalities can exclude a colour if the third comparison is already
paid for by a high edge or a contact common to the rows.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H S L D : Finset V} {p f : V → V}

def Repeat (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (p : V → V) :=
  ∃ i ∈ D, ∃ x ∈ anchors G H i, ∃ y ∈ anchors G H i, x ≠ y ∧ p x = p y

/-- A contact in one row cannot match any entry of another. An entry already
in the first row cannot match it without creating surplus there. -/
def Exclude (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (p f : V → V) :=
  ∃ i ∈ D, ∃ j ∈ D, ∃ x ∈ anchors G H i, ∀ y ∈ anchors G H j,
    (x ≠ y ∧ y ∈ anchors G H i) ∨ (extra (base G H p) f).Adj (p x) (p y)

/-- The first alternative applies to arbitrary connected low components. -/
def Secured (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (p f : V → V) :=
  Repeat G H D p ∨ (TwoConnOn G D ∧ Exclude G H D p f) ∨
    (FourTree G D ∧ ∃ x ∈ H, ∃ y ∈ H, 0 < degIn G D x ∧ 0 < degIn G D y ∧
      (extra (base G H p) f).Adj (p x) (p y))

theorem extend (ls : L ⊆ lo G S)
    (ind : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → p x ≠ p y)
    (safe : ∀ D, Component G L D → Secured G (S \ L) D p f)
    (col : ColOn (extra (base G (S \ L) p) f) ((S \ L).image p) 4) : ColOn G S 4 := by
  classical
  let U := S \ L
  let J := extra (base G U p) f
  obtain ⟨g,k,hg⟩ := col
  let c := g ∘ p
  have bound (x) (a : x ∈ U) : c x < 4 := k _ (mem_image_of_mem _ a)
  have diff (x) (a : x ∈ U) (y) (b : y ∈ U) (e : J.Adj (p x) (p y)) : c x ≠ c y :=
    hg _ (mem_image_of_mem _ a) _ (mem_image_of_mem _ b) e
  have good (x) (a : x ∈ U) (y) (b : y ∈ U) (e : G.Adj x y) : c x ≠ c y :=
    diff x a y b (.inl ⟨ind x a y b e,x,mem_filter.mpr ⟨a,rfl⟩,y,mem_filter.mpr ⟨b,rfl⟩,e⟩)
  have colL : ListCol G L (residual G S L c) := by
    apply list_components
    intro D comp
    by_contra no
    have enough (i) (a : i ∈ D) : degIn G D i ≤ (residual G S L c i).card := by
      rw [comp.degree a]
      exact residual_degree ls c _ (comp.sub a)
    have inj (i) (a : i ∈ D) : Set.InjOn c ↑(anchors G U i) := by
      by_contra n
      have t := residual_surplus ls (comp.sub a) n
      rw [← comp.degree a] at t
      exact no (listCol_of_surplus comp.conn enough a t)
    rcases safe D comp with ⟨i,a,x,b,y,d,n,e⟩ | ⟨conn,i,a,j,b,x,h,rule⟩ |
      ⟨tree,x,xh,y,yh,l,r,edge⟩
    · exact n (inj i a b d (congrArg g e))
    · obtain ⟨W,eq⟩ := lists_equal conn comp.nonempty enough no
      have same (v) (u : v ∈ D) : (anchors G U v).image c = range 4 \ W := by
        rw [← (eq v u).1]
        exact (Finset.sdiff_sdiff_eq_self (image_subset_iff.mpr
          (fun z (t : z ∈ anchors G U v) => mem_range.mpr (bound z (mem_anchors.mp t).1)))).symm
      have hit : c x ∈ (anchors G U j).image c := by
        rw [same j b,← same i a]
        exact mem_image_of_mem _ h
      obtain ⟨y,d,e⟩ := mem_image.mp hit
      rcases rule y d with ⟨n,t⟩|edge
      · exact n (inj i a h t e.symm)
      exact diff _ (mem_anchors.mp h).1 _ (mem_anchors.mp d).1 edge e.symm
    obtain ⟨z,_,same⟩ := tree.constant _ ⟨fun _ _ => sdiff_subset,enough,no⟩
    have forced (w) (i : w ∈ U) (s : 0 < degIn G D w) : c w = z := by
      obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp s
      apply same v hv _ (mem_range.mpr (bound _ i))
      intro avail
      exact (mem_sdiff.mp avail).2 (mem_image_of_mem c (mem_anchors.mpr ⟨i,e.symm⟩))
    exact diff x xh y yh edge ((forced _ xh l).trans (forced _ yh r).symm)
  obtain ⟨d,kd,valid⟩ := glue (fun x a => mem_range.mpr (bound x a)) good colL
  exact ⟨d,fun _ a => mem_range.mp (kd _ a),valid⟩

variable [Fintype V]

/-- In a critical graph the only way a successful local assignment can
fail globally is a five on six original highs, with four cycling arrows. -/
theorem square (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (budget : Budget (hi G S) p f)
    (ind : ∀ x ∈ hi G S, ∀ y ∈ hi G S, G.Adj x y → p x ≠ p y)
    (safe : ∀ D, Component G (lo G S) D → Secured G (hi G S) D p f) :
    ∃ W, Trap G (hi G S) p f W ∧ (singles (hi G S) p W).card = 4 ∧
      (singles (hi G S) p W).image f = singles (hi G S) p W ∧
      ∀ x ∈ singles (hi G S) p W, f (f x) ≠ x := by
  obtain ⟨W,t,_⟩ := obstruction two
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) budget
    (fun col => m.crit.bad (extend (L := lo G S) Subset.rfl ind safe col))
  exact ⟨W,t,t.permutes two budget⟩

theorem repeat_all (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (pairs : ∀ x ∈ (S \ L).image p, (bucket (S \ L) p x).card ≤ 2)
    (ind : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → p x ≠ p y)
    (hit : ∀ D, Component G L D → Repeat G (S \ L) D p) : ColOn G S 4 :=
  extend ls ind (fun D h => .inl (hit D h)) (agreements two join pairs)


omit [Fintype V] [DecidableRel G.Adj] in
/-- Realize any matching by a map with fibres of order at most two. -/
theorem matching {T : Type} (a b : T → V) (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ i j, a i ≠ b j) (apart : ∀ i, ¬ G.Adj (a i) (b i)) (H : Finset V) :
    ∃ p : V → V, (∀ x ∈ H.image p, (bucket H p x).card ≤ 2) ∧
      (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → p x ≠ p y) ∧ (∀ i, p (a i) = p (b i)) ∧
      ∀ x ∈ H, (∀ i, a i ≠ x) → (∀ i, b i ≠ x) → p x = x ∧ bucket H p x = {x} := by
  classical
  let p := Function.extend b a id
  have pre (x : V) : p x = x ∨ ∃ i, x = b i ∧ p x = a i := by
    by_cases h : ∃ i, b i = x
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i,rfl,ib.extend_apply _ _ _⟩
    exact .inl (Function.extend_apply' _ _ _ h)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro x _
    by_cases e : ∃ i, a i = x
    · obtain ⟨i,rfl⟩ := e
      have sub : bucket H p (a i) ⊆ {a i,b i} := by
        intro y h
        have k := (mem_filter.mp h).2
        rcases pre y with r|⟨j,l,r⟩
        · exact mem_insert.mpr (.inl (r.symm.trans k))
        have eq := ia (r.symm.trans k)
        subst j
        exact mem_insert_of_mem (mem_singleton.mpr l)
      exact (card_le_card sub).trans (card_pair (sep i i)).le
    have sub : bucket H p x ⊆ {x} := by
      intro y h
      have k := (mem_filter.mp h).2
      rcases pre y with r|⟨j,_,r⟩
      · exact mem_singleton.mpr (r.symm.trans k)
      exact (e ⟨j,r.symm.trans k⟩).elim
    exact (card_le_card sub).trans (by simp)
  · intro x _ y _ adj e
    rcases pre x with r|⟨i,l,r⟩ <;> rcases pre y with s|⟨j,k,s⟩
    · exact adj.ne (r.symm.trans (e.trans s))
    · exact apart j (by rwa [← r.symm.trans (e.trans s),← k])
    · exact apart i (by rw [← s.symm.trans (e.symm.trans r),← l]; exact adj.symm)
    have eq := ia (r.symm.trans (e.trans s))
    subst j
    exact adj.ne (l.trans k.symm)
  · intro i
    have n : ¬∃ j, b j = a i := by rintro ⟨j,h⟩; exact sep i j h.symm
    exact (Function.extend_apply' _ _ _ n).trans (ib.extend_apply _ _ i).symm
  intro x hx l r
  have fix : p x = x := (pre x).resolve_right (by rintro ⟨i,h,_⟩; exact r i h.symm)
  refine ⟨fix,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,fix⟩))⟩
  intro y hy
  have e := (mem_filter.mp hy).2
  rcases pre y with n|⟨j,_,m⟩
  · exact mem_singleton.mpr (n.symm.trans e)
  exact (l j (m.symm.trans e)).elim

omit [Fintype V] in
/-- Two ordinary arrows suffice when one comparison is already forced.
The saved comparison may come from a common neighbour or a high edge. -/
theorem two_arrows {i j x y a b : V} (u : i ∈ D) (v : j ∈ D)
    (r : x ∈ anchors G H i) (row : anchors G H j = {a,b,y})
    (free : (x ≠ y ∧ y ∈ anchors G H i) ∨ (G.Adj x y ∧ p x ≠ p y))
    (l : p x ≠ p a) (s : p x ≠ p b) (fa : f (p a) = p x) (fb : f (p b) = p x) :
    Exclude G H D p f := by
  refine ⟨i,u,j,v,x,r,?_⟩
  intro z h
  have zh := (mem_anchors.mp h).1
  rw [row] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact .inr (.inr ⟨l,.inr fa⟩)
  · exact .inr (.inr ⟨s,.inr fb⟩)
  rcases free with k|⟨e,n⟩
  · exact .inl k
  exact .inr (.inl ⟨n,x,mem_filter.mpr ⟨(mem_anchors.mp r).1,rfl⟩,
    _,mem_filter.mpr ⟨zh,rfl⟩,e⟩)


/-- For adjacent tails in a row, it suffices to have an outside contact
already separated from all remaining entries of that row. -/
def Shot (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (a b z : V) :=
  TwoConnOn G D ∧ z ≠ a ∧ z ≠ b ∧ ∃ i ∈ D, ∃ j ∈ D, z ∈ anchors G H i ∧
    ∀ y ∈ anchors G H j, y = a ∨ y = b ∨ G.Adj z y ∨ (z ≠ y ∧ y ∈ anchors G H i)

/-- Each component reserves two different high vertices in one row.
Nonadjacent tails are identified. Adjacent tails point together.
No restriction on the number of incoming arrows or on directed cycles. -/
theorem paired (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (a b : Row G L → V) (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ d e, a d ≠ b e)
    (row : ∀ d, ∃ i ∈ d.val, a d ∈ anchors G (S \ L) i ∧ b d ∈ anchors G (S \ L) i)
    (shot : ∀ d, G.Adj (a d) (b d) → ∃ z, Shot G (S \ L) d.val (a d) (b d) z) :
    ColOn G S 4 := by
  classical
  let U := S \ L
  let R := Row G L
  let P := fun d => G.Adj (a d) (b d)
  let T := {d // ¬P d}
  obtain ⟨p,cap,ind,eq,free⟩ := matching (fun d : T => a d.val) (fun d : T => b d.val)
    (fun _ _ e => Subtype.ext (ia e)) (fun _ _ e => Subtype.ext (ib e))
    (fun _ _ => sep _ _) (fun d => d.property) U
  have ah (d) : a d ∈ U := by
    obtain ⟨_,_,k,_⟩ := row d
    exact (mem_anchors.mp k).1
  have bh (d) : b d ∈ U := by
    obtain ⟨_,_,_,k⟩ := row d
    exact (mem_anchors.mp k).1
  have left (d) (h : P d) : p (a d) = a d ∧ bucket U p (a d) = {a d} :=
    free _ (ah d) (fun i e => i.property ((ia e).symm ▸ h)) (fun _ => (sep _ _).symm)
  have right (d) (h : P d) : p (b d) = b d ∧ bucket U p (b d) = {b d} :=
    free _ (bh d) (fun _ => sep _ _) (fun i e => i.property ((ib e).symm ▸ h))
  let B := {d // P d}
  choose z hz using (fun d : B => shot d.val d.property)
  let out := fun (x : V) (d : B) => x = a d.val ∨ x = b d.val
  let f := fun x => if h : ∃ d, out x d then p (z h.choose) else x
  have aimAt (x) (d : B) (r : out x d) : f x = p (z d) := by
    have k : ∃ d, out x d := ⟨d,r⟩
    have e : k.choose = d := by
      rcases k.choose_spec with l|l <;> rcases r with u|u
      · exact Subtype.ext (ia (l.symm.trans u))
      · exact (sep _ _ (l.symm.trans u)).elim
      · exact (sep _ _ (u.symm.trans l)).elim
      exact Subtype.ext (ib (l.symm.trans u))
    unfold f
    rw [dite_eq_left k,e]
  have active (x) (h : f x ≠ x) : ∃ d, out x d := by
    by_contra n
    simp [f,n] at h
  have budget : Budget U p f := by
    intro x a
    refine ⟨cap _ a,?_⟩
    intro size
    by_contra n
    obtain ⟨d,l|l⟩ := active _ n
    · rw [l,(left _ d.property).2] at size; simp at size
    rw [l,(right _ d.property).2] at size; simp at size
  have col := companions two join budget
  have painted : ColOn (extra (base G U p) f) (U.image p) 4 := by
    apply col
    intro x _ n
    obtain ⟨d,r⟩ := active _ n
    obtain ⟨l,u⟩ := left _ d.property
    obtain ⟨k,v⟩ := right _ d.property
    have s := aimAt _ d r
    rcases r with rfl|rfl
    · refine ⟨_,mem_filter.mpr ⟨ah _,l⟩,_,bh _,d.property,?_,?_,?_⟩
      · rw [k]; exact (sep _ _).symm
      · rw [k,v,card_singleton]
      rw [k,s,aimAt _ d (.inr rfl)]
    refine ⟨_,mem_filter.mpr ⟨bh _,k⟩,_,ah _,d.property.symm,?_,?_,?_⟩
    · rw [l]; exact sep _ _
    · rw [l,u,card_singleton]
    rw [l,s,aimAt _ d (.inl rfl)]
  refine extend ls ind ?_ painted
  intro D comp
  let d : R := ⟨D,comp⟩
  by_cases h : P d
  case neg =>
    obtain ⟨i,u,v,w⟩ := row d
    exact .inl ⟨i,u,_,v,_,w,sep d d,eq ⟨d,h⟩⟩
  let e : B := ⟨d,h⟩
  obtain ⟨conn,na,nb,i,m,j,n,t,rule⟩ := hz e
  have zh := (mem_anchors.mp t).1
  refine .inr (.inl ⟨conn,i,m,j,n,_,t,?_⟩)
  intro y k
  rcases rule y k with rfl|rfl|adj|same
  · obtain ⟨r,l⟩ := left _ h
    refine .inr (.inr ⟨?_,.inr ?_⟩)
    · intro u
      have b : z e ∈ bucket U p (a d) := mem_filter.mpr ⟨zh,u.trans r⟩
      exact na (mem_singleton.mp (l ▸ b))
    rw [r]; exact aimAt _ e (.inl rfl)
  · obtain ⟨r,l⟩ := right _ h
    refine .inr (.inr ⟨?_,.inr ?_⟩)
    · intro u
      have b : z e ∈ bucket U p (b d) := mem_filter.mpr ⟨zh,u.trans r⟩
      exact nb (mem_singleton.mp (l ▸ b))
    rw [r]; exact aimAt _ e (.inr rfl)
  · have yh := (mem_anchors.mp k).1
    exact .inr (.inl ⟨ind _ zh _ yh adj,_,mem_filter.mpr ⟨zh,rfl⟩,
      _,mem_filter.mpr ⟨yh,rfl⟩,adj⟩)
  exact .inl same

/-- Choose one row per component. If every k chosen rows jointly offer
at least 2k contacts, with a shot for each adjacent pair, four colours suffice.
One may restrict the offers to a subset of any row. -/
theorem row_hall (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (R : Row G L → Finset V)
    (row : ∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (S \ L) i)
    (ok : ∀ d, ∀ x ∈ R d, ∀ y ∈ R d, G.Adj x y →
      ∃ z, Shot G (S \ L) d.val x y z)
    (hall : ∀ A : Finset (Row G L), 2 * A.card ≤ (A.biUnion R).card) :
    ColOn G S 4 := by
  classical
  let P := fun e : Row G L × Bool => R e.1
  have cover (A : Finset (Row G L × Bool)) : A.card ≤ (A.biUnion P).card := by
    let B := A.image Prod.fst
    have sub : A ⊆ B ×ˢ (univ : Finset Bool) :=
      fun e h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩
    have t := card_le_card sub
    rw [card_product,card_univ,Fintype.card_bool,mul_comm] at t
    apply (t.trans (hall B)).trans
    apply card_le_card
    intro x h
    obtain ⟨d,a,b⟩ := mem_biUnion.mp h
    obtain ⟨e,k,rfl⟩ := mem_image.mp a
    exact mem_biUnion.mpr ⟨e,k,b⟩
  obtain ⟨u,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp cover
  let a := fun d => u (d,false)
  let b := fun d => u (d,true)
  have sep (d e) : a d ≠ b e := fun k => Bool.false_ne_true (congrArg Prod.snd (inj k))
  apply paired ls two join a b (fun _ _ t => congrArg Prod.fst (inj t))
    (fun _ _ t => congrArg Prod.fst (inj t)) sep
  · intro d
    obtain ⟨i,m,s⟩ := row d
    exact ⟨i,m,s (h (d,false)),s (h (d,true))⟩
  exact fun d => ok d _ (h (d,false)) _ (h (d,true))

/-- Local sufficient condition for row Hall. A chosen triple with one
private contact and two contacts used at most twice has load 2+1+1. -/
theorem row_load (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (R : Row G L → Finset V)
    (row : ∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (S \ L) i)
    (ok : ∀ d, ∀ x ∈ R d, ∀ y ∈ R d, G.Adj x y →
      ∃ z, Shot G (S \ L) d.val x y z)
    (w : Row G L → V → ℕ) (support : ∀ d x, 0 < w d x → x ∈ R d)
    (need : ∀ d, 4 ≤ ∑ x, w d x) (cap : ∀ x, ∑ d, w d x ≤ 2) : ColOn G S 4 := by
  apply row_hall ls two join R row ok
  intro A
  let B := A.biUnion R
  have lo (d) (a : d ∈ A) : 4 ≤ ∑ x ∈ B, w d x := by
    apply (need d).trans_eq
    symm
    apply sum_subset (subset_univ _)
    intro x _ n
    exact Nat.eq_zero_of_not_pos (fun k => n (mem_biUnion.mpr ⟨d,a,support _ _ k⟩))
  have hi (x) (_ : x ∈ B) : ∑ d ∈ A, w d x ≤ 2 :=
    (sum_le_sum_of_subset (subset_univ A)).trans (cap x)
  have u := sum_le_sum lo
  have v := sum_le_sum hi
  rw [sum_const,smul_eq_mul,sum_comm] at u
  rw [sum_const,smul_eq_mul] at v
  change 2 * A.card ≤ B.card
  omega


/-- Every choice of rows meeting the local condition has a Hall shortage. -/
def Shortage (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  (∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2) →
  ∀ R : Row G (lo G S) → Finset V,
    (∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (hi G S) i) →
    (∀ d, ∀ x ∈ R d, ∀ y ∈ R d, G.Adj x y → ∃ z, Shot G (hi G S) d.val x y z) →
    ∃ A : Finset (Row G (lo G S)), (A.biUnion R).card < 2 * A.card

theorem shortage (m : Core G S) : Shortage G S := by
  intro two R row ok
  by_contra! hall
  exact m.crit.bad (row_hall (L := lo G S) Subset.rfl two
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) R row ok hall)

/-- Conditional reduction. The two bounds on the remaining graphs are open. -/
theorem book_of_shortage
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Shortage G S → Bounds G S)
    (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_reduced _ k hk
  intro V ft eq G adj S m big five
  exact h V G S m big five (shortage m)

end ThreeEdges.Arrows
