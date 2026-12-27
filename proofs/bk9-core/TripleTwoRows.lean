import TripleBoundary

/-! Two mixed stationary rows marking two terminals. See docs/TRIANGLE_TWO_ROWS.md. -/
namespace TripleTwoRows
open Finset TripleReturn TripleCascade TripleBoundary

local notation "C" => Fin 3

/-- At an ancestor turning 0 to 1, a sixth edge of color 1 is
harmless even for the potentially troublesome turn fixing 1.
The selector's single port follows the ancestor. -/
theorem discount (z : C) (d : Bool) :
    View.good 0 (if d then flip z 0 else 0) 0 ∧
    View.good 1 (if d then flip z 0 else 0) 1 ∧
    (z = 1 → View.good 1 (flip z 1) 0 ∧ View.good 1 (flip z 1) 1) := by
  revert z d
  decide

/-- A turn at the root fixing the omitted color cannot fail at
a doubled contact in either of the other colors. -/
theorem root_turn (x i b : C) (root : i ≠ x) (dbl : b ≠ i)
    (live : b ≠ x) : flip x i = b ∧ flip x b = i := by
  revert x i b
  decide

/-- If the two assigned rows meet a terminal, their pair colors
are both 0 unless the terminal has two effective bans. -/
theorem overlap (x c b u v : C)
    (x0 : x ≠ 0) (own : c ≠ x) (ban : b ≠ x) (cb : c ≠ b)
    (other : u = x ∨ u = 0) (v' : v = x ∨ v = 0) (uv : u ≠ v)
    (full : v = x ∨ v = b → c = u) :
    c = 0 ∧ (u = 0 ∧ v = x ∨ u = x ∧ v = 0) := by
  revert x c b u v
  decide

section
open scoped Classical
variable {E L : Type}
namespace Site
/-- Only the incidences at a single outside vertex. Port 0 is
the single port, for every occupied guard. -/
structure Data (E L : Type) [Fintype E] where
  l : E → L
  c : E → C
  p : E → C
  used : L → Prop
  incoming : L → C
  sixth : L → Option C
  cap : ∀ i, (univ.filter fun e => c e = i).card ≤ 2
  single : ∀ e, used (l e) → p e = 0 → c e ≠ incoming (l e) →
    sixth (l e) = some (c e)
  doubled : ∀ e, used (l e) → p e ≠ 0 → c e ≠ incoming (l e)

namespace Data
variable [Fintype E] (P : Data E L)
def Dart (e : E) := P.used (P.l e) ∧ P.p e ≠ 0
noncomputable def darts := univ.filter P.Dart
noncomputable def active (z : C) := univ.filter fun e => P.c e ≠ z
noncomputable def onLabel (z : C) (h : L) := (P.active z).filter fun e => P.l e = h
def Cover (z : C) (h : L) := ∀ i : C, ∃ e ∈ P.onLabel z h, P.p e = i
def Clear (z : C) := (∃ e ∈ P.active z, P.Dart e) ∧ (∀ h, ¬ P.Cover z h) ∧
  ∀ h, (P.onLabel z h).card ≤ 3
def Direct (z : C) := ∃ e ∈ P.active z, P.Dart e ∧ P.incoming (P.l e) ≠ z ∧
  ((P.active z).filter fun f => P.l f ≠ P.l e).card ≤ 1

/-- Two distinct doubled rows at the outlet. If they have the
same color, the sixth edge is forced to the complementary color. -/
def Receipt (h : L) := P.used h ∧ (∃ f, P.l f = h ∧ P.p f = 0 ∧ P.c f ≠ P.incoming h) ∧ ∃ u v,
  P.l u = h ∧ P.l v = h ∧ P.p u ≠ 0 ∧ P.p v ≠ 0 ∧ u ≠ v ∧
  (P.c u = P.c v → ∃ b, P.sixth h = some b ∧ b ≠ P.incoming h ∧ b ≠ P.c u)

theorem size (z : C) : (P.active z).card ≤ 4 := by
  obtain ⟨a,b,f⟩ := (by decide : ∀ i : C, ∃ a b : C, ∀ j : C, j ≠ i → j = a ∨ j = b) z
  let s (i : C) := univ.filter fun e => P.c e = i
  have sub : P.active z ⊆ s a ∪ s b := by
    intro e m
    simpa [s] using f _ (mem_filter.mp m).2
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (P.cap a) (P.cap b)))

theorem three {u v w : E} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (cu : P.c u = P.c v) (cw : P.c w = P.c u) : False := by
  classical
  have sub : ({u,v,w} : Finset E) ⊆ univ.filter fun e => P.c e = P.c u := by
    intro e m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by grind⟩
  have n := (card_le_card sub).trans (P.cap _)
  simp [uv,uw,vw] at n

theorem large_label (z : C) (n : 3 ≤ P.darts.card) (blocked : ¬ P.Clear z) :
    ∃ h, 3 ≤ (P.onLabel z h).card ∧ (P.Cover z h ∨ 4 ≤ (P.onLabel z h).card) := by
  classical
  have live : ∃ e ∈ P.active z, P.Dart e := by
    by_contra! no
    have sub : P.darts ⊆ univ.filter fun e => P.c e = z := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,by_contra fun ne =>
        no _ (mem_filter.mpr ⟨mem_univ _,ne⟩) (mem_filter.mp he).2⟩
    have := (card_le_card sub).trans (P.cap z)
    omega
  by_cases ex : ∃ h, P.Cover z h
  · obtain ⟨h,c⟩ := ex
    have save := c
    choose g m eq using c
    have inj := Function.LeftInverse.injective (g := P.p) eq
    have k := card_le_card_of_injOn (s := (univ : Finset C)) (t := P.onLabel z h)
      g (fun e _ => m e) inj.injOn
    rw [card_univ,Fintype.card_fin] at k
    exact ⟨h,k,.inl save⟩
  by_contra! no
  exact blocked ⟨live,not_exists.mp ex,fun h => by
    by_contra! big
    have := no h (by omega)
    have := this.2
    omega⟩

/-- Four active rows on one guard with no active contact on
the single port must all be doubled. -/
theorem forced (z : C) (n : 3 ≤ P.darts.card)
    (short : ∀ h, ¬ P.used h → (P.onLabel z h).card ≤ 2)
    (blocked : ¬ P.Clear z) (sync : ¬ P.Direct z)
    (unique : ∀ h, P.used h → ∀ u v, P.l u = h → P.l v = h →
      P.p u = 0 → P.p v = 0 → P.c u ≠ P.incoming h → P.c v ≠ P.incoming h → u = v)
    (port : ∀ h, P.used h → ∀ j, (univ.filter fun e => P.l e = h ∧ P.p e = j).card ≤ 2) :
    ∃ h, P.used h ∧ P.incoming h = z ∧ (P.Receipt h ∨
      (4 ≤ P.darts.card ∧ 4 ≤ (P.onLabel z h).card)) := by
  classical
  obtain ⟨h,big,alt⟩ := P.large_label z n blocked
  have used : P.used h := by_contra fun g => by have := short h g; omega
  have hit (i : C) (small : ¬ ∃ e ∈ P.onLabel z h, P.p e ≠ i) : False := by
    push Not at small
    have sub : P.onLabel z h ⊆ univ.filter fun e => P.l e = h ∧ P.p e = i :=
      fun e a => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2,small e a⟩
    have := (card_le_card sub).trans (port h used i)
    omega
  have inc : P.incoming h = z := by
    by_contra ne
    apply sync
    obtain ⟨e,m,p⟩ := not_not.mp (hit 0)
    obtain ⟨a,l⟩ := mem_filter.mp m
    refine ⟨e,a,⟨l.symm ▸ used,p⟩,by rwa [l],?_⟩
    rw [l]
    have sum := card_filter_add_card_filter_not (s := P.active z) (fun e => P.l e = h)
    have s : (P.onLabel z h).card + ((P.active z).filter fun f => P.l f ≠ h).card = (P.active z).card := by simpa [onLabel] using sum
    have := P.size z
    omega
  refine ⟨h,used,inc,?_⟩
  by_cases cover : P.Cover z h
  · left
    choose g m eq using cover
    have inj := Function.LeftInverse.injective (g := P.p) eq
    have l (i) := (mem_filter.mp (m i)).2
    have c : P.c (g 0) ≠ P.incoming h := inc.symm ▸ (mem_filter.mp (mem_filter.mp (m 0)).1).2
    refine ⟨used,⟨g 0,l 0,eq 0,c⟩,g 1,g 2,l 1,l 2,by rw [eq]; decide,by rw [eq]; decide,
      inj.ne (by decide),?_⟩
    intro same
    have q := P.single (g 0) ((l 0).symm ▸ used) (eq 0) (by rwa [l])
    rw [l] at q
    exact ⟨_,q,c,fun clash => P.three (inj.ne (by decide)) (inj.ne (by decide))
      (inj.ne (by decide)) same clash⟩
  right
  have four := alt.resolve_left cover
  obtain ⟨p,miss⟩ := not_forall.mp cover
  have sub : P.onLabel z h ⊆ P.darts := by
    intro e m
    have l := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,l.symm ▸ used,?_⟩
    intro p0
    obtain ⟨j,j0,jp⟩ := (by decide : ∀ p : C, ∃ j : C, j ≠ 0 ∧ j ≠ p) p
    have nz : p ≠ 0 := fun a => miss ⟨e,m,p0.trans a.symm⟩
    have only : P.onLabel z h ⊆
        (univ.filter fun f => P.l f = h ∧ P.p f = j) ∪ {e} := by
      intro f mf
      obtain ⟨a,t⟩ := mem_filter.mp mf
      have pn : P.p f ≠ p := fun g => miss ⟨f,mf,g⟩
      by_cases eq : P.p f = 0
      · exact mem_union.mpr (.inr (mem_singleton.mpr (unique h used f e t l eq p0
          (by rw [inc]; exact (mem_filter.mp a).2)
          (by rw [inc]; exact (mem_filter.mp (mem_filter.mp m).1).2))))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,t,by omega⟩))
    have le := (card_le_card only).trans (card_union_le _ _)
    have bound := port h used j
    rw [card_singleton] at le
    omega
  exact ⟨four.trans (card_le_card sub),four⟩
end Data
end Site
end

private theorem last_color (r a c d : C) (ar : a ≠ r) (cr : c ≠ r)
    (dr : d ≠ r) (ac : a ≠ c) (ad : a ≠ d) : c = d := by
  by_contra h
  exact opposite r a c d ar.symm cr.symm ac dr ad.symm (Ne.symm h)

/-- Two disjoint pairs of doubled rows from one owner must
both be mixed. A constant pair forces the opposite sixth color,
which precludes a second constant pair. -/
theorem unique_pair (r a b c d : C) (q : Option C)
    (ra : a ≠ r) (rb : b ≠ r) (rc : c ≠ r) (rd : d ≠ r)
    (ac : a = b → a ≠ c ∧ a ≠ d) (ca : c = d → c ≠ a ∧ c ≠ b)
    (one : a = b → ∃ x, q = some x ∧ x ≠ r ∧ x ≠ a)
    (two : c = d → ∃ x, q = some x ∧ x ≠ r ∧ x ≠ c) :
    a ≠ b ∧ c ≠ d := by
  have p : a = b → c = d := fun h => last_color r a c d ra rc rd (ac h).1 (ac h).2
  have s : c = d → a = b := fun h => last_color r c a b rc ra rb (ca h).1 (ca h).2
  have n : a ≠ b := by
    intro h
    obtain ⟨x,hx,xr,xa⟩ := one h
    obtain ⟨y,hy,yr,yc⟩ := two (p h)
    have eq : x = y := Option.some.inj (hx.symm.trans hy)
    exact opposite r a c x ra.symm rc.symm (ac h).1 xr xa (eq.symm ▸ yc)
  exact ⟨n,fun e => n (s e)⟩


/-- Each outside vertex records its doubled contacts, marks (with
multiplicity), and three flags. A repeated receipt is one of the
two receipts from a single owner paying twice. -/
structure Outlet where
  d : ℕ
  marks : ℕ
  paid : ℕ
  repeated : ℕ
  heavy : ℕ
  waste : ℕ
  terminal : ℕ
  localBound : d + waste ≤ marks + paid + heavy
  cost : paid + repeated + heavy ≤ marks
  separate : 2 * repeated + 2 * heavy + terminal ≤ marks

namespace Outlet
variable {V : Type} (s : Finset V) (a : V → Outlet)

/-- Count marks in two ways. The two marked terminals are
disjoint from heavy outlets and from repeated receipts. -/
theorem totals :
    (∑ v ∈ s, (a v).d) + (∑ v ∈ s, (a v).waste) ≤
      (∑ v ∈ s, (a v).marks) + (∑ v ∈ s, (a v).paid) + (∑ v ∈ s, (a v).heavy) ∧
    (∑ v ∈ s, (a v).paid) + (∑ v ∈ s, (a v).repeated) + (∑ v ∈ s, (a v).heavy) ≤
      (∑ v ∈ s, (a v).marks) ∧
    2 * (∑ v ∈ s, (a v).repeated) + 2 * (∑ v ∈ s, (a v).heavy) +
      (∑ v ∈ s, (a v).terminal) ≤ (∑ v ∈ s, (a v).marks) := by
  refine ⟨?_,?_,?_⟩
  · simp only [← sum_add_distrib]
    exact sum_le_sum fun v _ => (a v).localBound
  · simp only [← sum_add_distrib]
    exact sum_le_sum fun v _ => (a v).cost
  · simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => (a v).separate
end Outlet

/-- n owners, j owners with two receipts, h heavy outlets, l
unissued marks, w wasted marks and u owners paying nothing. -/
theorem count (n j h l w u m p : ℕ)
    (marks : m + l = n + 3) (receipts : p + u = n + j)
    (darts : 3*n + 1 + w ≤ m + p + h)
    (cost : p + 2*j + h ≤ m) (separate : 4*j + 2*h + 2 ≤ m)
    (one : h ≤ 1) (child : 2 ≤ n)
    (color : n = 2 → h = 0) :
    l = 0 ∧ u = 0 ∧ w = 0 ∧
      ((n = 2 ∧ j = 0 ∧ h = 0) ∨ (n = 3 ∧ j + h = 1)) := by
  have : n + 2*j + 2*l + w ≤ 5 := by omega
  omega

/-- With a child and no discount, a root receipt must be mixed.
If it had two 1's, every child and the sixth row would read 2. -/
theorem root_mixed (b q c : C) (b0 : b ≠ 0) (q0 : q ≠ 0)
    (qb : q ≠ b) (c0 : c ≠ 0) (cb : c ≠ b) (issued : q ≠ c) : False :=
  opposite 0 b q c b0.symm q0.symm qb.symm c0 cb issued.symm

/-- Both colors at a root receipt need two actual marks, since a
single actual mark allows the root turn fixing the omitted color.
The receipt also needs the sixth edge there, so a child would
give a third mark at this same vertex. -/
theorem mixed_cost (realMarks virtualMarks : ℕ) (a b x : C)
    (distinct : a ≠ b) (marked : 1 ≤ realMarks)
    (root : realMarks = 1 → a = x ∧ b = x)
    (issued : 1 ≤ virtualMarks) (small : realMarks + virtualMarks ≤ 2) : False := by
  obtain ⟨ax,bx⟩ := root (by omega)
  exact distinct (ax.trans bx.symm)

/-- The root cannot pay with a child and no discount. -/
theorem no_child (n j h l w u m p : ℕ)
    (marks : m + l = n + 3) (receipts : p + u = n + j)
    (darts : 3*n + 1 + w ≤ m + p + h)
    (cost : p + 2*j + h ≤ m) (separate : 4*j + 2*h + 2 ≤ m)
    (one : h ≤ 1) (color : n = 2 → h = 0)
    (root : 2 ≤ n → l = 0 → 1 ≤ u) : n ≤ 1 := by
  by_contra! child
  obtain ⟨hl,hu,_,_⟩ := count n j h l w u m p marks receipts darts cost separate
    one child color
  have := root child hl
  omega

/-- A receipt claimed by a root with a child when every virtual
mark was issued. The pair has colors a,b and the child color c.
The sixth edge of color q hits the receipt vertex, so the mark
for c lands there too. -/
def RootClaim := ∃ (a b q c x : C) (r v : ℕ),
  a ≠ 0 ∧ c ≠ 0 ∧ q ≠ c ∧
  (a = b → q ≠ 0 ∧ q ≠ a ∧ c ≠ a) ∧
  1 ≤ r ∧ (r = 1 → a = x ∧ b = x) ∧ 1 ≤ v ∧ r + v ≤ 2

theorem root_impossible : ¬ RootClaim := by
  rintro ⟨a,b,q,c,x,r,v,a0,c0,qc,same,mark,turn,issue,bound⟩
  by_cases ab : a = b
  · obtain ⟨q0,qa,ca⟩ := same ab
    exact root_mixed a q c a0 q0 qa c0 ca qc
  exact mixed_cost r v a b x ab mark turn issue bound

/-- Reduction from a finite collection of normalized outlets,
with the forest totals and the root incidence data, to one owner. -/
theorem single_owner {V : Type} (s : Finset V) (a : V → Outlet)
    (n j l u : ℕ) (pos : 1 ≤ n)
    (darts : (∑ v ∈ s, (a v).d) = 3*n + 1)
    (marks : (∑ v ∈ s, (a v).marks) + l = n + 3)
    (receipts : (∑ v ∈ s, (a v).paid) + u = n + j)
    (repeatCount : (∑ v ∈ s, (a v).repeated) = 2*j)
    (term : (∑ v ∈ s, (a v).terminal) = 2)
    (heavy : (∑ v ∈ s, (a v).heavy) ≤ 1)
    (color : n = 2 → (∑ v ∈ s, (a v).heavy) = 0)
    (root : 2 ≤ n → l = 0 → u = 0 → RootClaim) : n = 1 := by
  obtain ⟨d,c,t⟩ := Outlet.totals s a
  rw [darts] at d
  rw [repeatCount] at c
  rw [repeatCount,term] at t
  have nz : 2 ≤ n → l = 0 → 1 ≤ u := by
    intro child issue
    have absent : u ≠ 0 := fun h => root_impossible (root child issue h)
    omega
  have := no_child n j _ l _ u _ _ marks receipts d c (by omega) heavy color nz
  omega

/-- At one owner the four root edges have to land on the two
other agreeing ends. A repeated end must be heavy. -/
theorem last_four (a b : ℕ) (four : a + b = 4) (left : a ≤ 2) (right : b ≤ 2) :
    a = 2 ∧ b = 2 := by omega

/-- Normalize the doubly marked terminal to 2. The singly marked
nonterminal has taken both 2 edges and forced the sixth edge to 1.
If fixing 2 fails, the second ban is 2 and fixing 0 at the
terminal requires a selector edge of color 2. -/
theorem one_overlap (c b q : C) (colors : (c = 0 ∧ b = 2) ∨ (c = 2 ∧ b = 0))
    (blocked : b = 2) (sixth : q = 1) (star : c = 0 → q = 2) : False := by
  grind

/-- If both terminals receive both marks, each needs three
active contacts fixing 0. Two 1's and two 2's come from doubled
ports. The last two contacts on the sixth row have the same color. -/
theorem both_overlap (q : C)
    (ones : 2 + (if q = 1 then 2 else 0 : ℕ) = 3) : False := by
  split at ones <;> omega

namespace Joint
/-- First two conditions are the two mixed rows, the third
condition asks for repair of the defect. The central nonterminal
and root make the same turn. -/
abbrev rows (u a b : C → C) :=
  View.good (u 0) (a 0) 2 ∧ View.good (u 0) (b 0) 1
abbrev done (u a b : C → C) := rows u a b ∧ View.good (u 0) (a 1) (b 2)

/-- Turn 1's terminal fixing 1, then root and center fixing 2.
Alternatively turn root, center and 1's terminal together fixing
2, then turn 2's terminal fixing 1. -/
theorem schedules :
    (rows id (flip 1) id ∧ done (flip 2) (flip 1) id) ∧
    (rows (flip 2) (flip 2) id ∧ done (flip 2) (flip 2) (flip 1)) := by decide

/-- The root guard can accommodate the preliminary move even
if the spare zero is on its original or its sixth edge. -/
theorem single (original sixth : Bool) (disjoint : original → ¬ sixth) :
    ∃ s : C,
      View.good 0 (if original then flip 1 0 else 0) s ∧
      View.good (flip 2 0) (if original then flip 1 0 else 0) s ∧
      (sixth → View.good 0 (flip 1 0) s) := by
  revert original sixth
  decide

/-- When the two edges of color 2 miss port i, fixing 1 is
possible unless a spare contact of color 0 is on i. -/
theorem preliminary (i : C) :
    ∃ z : C, flip z i = 1 ∧ ∀ j : C, j ≠ i →
      View.good (flip 1 2) 2 (flip z j) ∧ View.good (flip 1 0) 0 (flip z j) := by
  revert i
  decide

/-- Even on a shared guard we can satisfy both terminals.
Port i sees 0 and 1, port j sees 0 and 2. Only the first turn
moves the 1 entry and only the second moves the 2 entry. -/
theorem joint_ports (i j : C) :
    ∃ z : C,
      View.good (flip 2 0) 0 (flip z i) ∧ View.good (flip 2 1) 1 (flip z i) ∧
      View.good (flip 1 0) 0 (flip z j) ∧ View.good (flip 1 2) 2 (flip z j) := by
  revert i j
  decide

/-- The zero row cannot be shared by the two blocked terminals.
That would put three distinct rows on the same selector port. -/
theorem no_shared_zero {E : Type} [DecidableEq E] (s : Finset E) (cap : s.card ≤ 2)
    (color : E → C) (x y w : E) (hx : x ∈ s) (hy : y ∈ s) (hw : w ∈ s)
    (cx : color x = 0) (cy : color y = 1) (cw : color w = 2) : False := by
  have sub : ({x,y,w} : Finset E) ⊆ s := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> assumption
  have xy : x ≠ y := by grind
  have xw : x ≠ w := by grind
  have yw : y ≠ w := by grind
  have := (card_le_card sub).trans cap
  simp [xy,xw,yw] at this


/-- Global guard choice for the last configuration when neither
preliminary move works. The first two Boolean flags tell whether
an edge meets each terminal. A row of color 1 or 2 can meet both.
A zero row can meet at most one by no_shared_zero. -/
theorem repair {L : Type} (g a b : L) (ag : a ≠ g) (bg : b ≠ g) (i j : C) :
    ∃ paint : L → C → C, (∀ h, Function.Bijective (paint h)) ∧
      paint g 0 = 0 ∧ View.good (flip 2 0) 0 (paint g 0) ∧
      rows (flip 2) (flip 2) id ∧ done (flip 2) (flip 2) (flip 1) ∧
      ∀ (x y : Bool) (c : C) (h : L) (p : C),
        (x → y → c ≠ 0) →
        (x → c ≠ 2 → h = a ∧ p = i) →
        (y → c ≠ 1 → h = b ∧ p = j) →
        View.good (if x then flip 2 c else c) c (paint h p) ∧
        View.good (if x then flip 2 c else c) (if y then flip 1 c else c) (paint h p) := by
  classical
  obtain ⟨z,hi0,hi1,hj0,hj2⟩ := joint_ports i j
  let paint (h : L) := if h = g then (id : C → C) else flip z
  refine ⟨paint,?_,by simp [paint],by simp [paint],
    schedules.2.1,schedules.2.2,?_⟩
  · intro h
    unfold paint
    split
    · exact Function.bijective_id
    · exact (flip_spec z).1
  intro x y c h p zero ha hb
  have any (d k : C) : View.good d d k := by revert d k; decide
  have rev (d e k : C) : View.good d e k → View.good e d k := by revert d e k; decide
  by_cases xa : x ∧ c ≠ 2
  · obtain ⟨rfl,rfl⟩ := ha xa.1 xa.2
    have stay : (if y then flip 1 c else c) = c := by
      split
      · have := zero xa.1 ‹y = true›
        have : c = 1 := by omega
        rw [this]; rfl
      · rfl
    rw [ite_eq_left xa.1,stay]
    simp only [paint,ite_eq_right ag,and_self]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact hi0
    · exact hi1
  have stay : (if x then flip 2 c else c) = c := by
    split
    · exact (flip_spec 2).2.1 c |>.mpr (by grind)
    · rfl
  rw [stay]
  refine ⟨any _ _,?_⟩
  split
  · rename_i hy
    by_cases ne : c = 1
    · subst c
      exact any 1 _
    obtain ⟨rfl,rfl⟩ := hb hy ne
    simp only [paint,ite_eq_right bg]
    apply rev
    rcases (show c = 0 ∨ c = 2 by omega) with rfl|rfl
    · exact hj0
    · exact hj2
  · exact any _ _
end Joint
end TripleTwoRows

#print axioms TripleTwoRows.Site.Data.forced
#print axioms TripleTwoRows.unique_pair
#print axioms TripleTwoRows.single_owner
#print axioms TripleTwoRows.Joint.repair
