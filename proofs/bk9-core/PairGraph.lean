import PairCount
import TriRingSum

/-! A lower bound on the number of extendable colorings of the highs.
Each pairing gives a partition into independently exchangeable parts. -/
namespace Reopen.Door.Clear.Tri.Signed.Binary
open SimpleGraph Finset Function BK9 BK9.GallaiForest LowEdge PairCount
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U A B F : Finset V} {x y z v : V} {g : V → ℕ} {S : Finset (Finset V)}

/-- Three partitions into pairs. -/
def mate (i : Fin 3) (c : ℕ) := c ^^^ (i.val + 1)

theorem inv (i) : Involutive (mate i) := by
  intro x
  simp [mate,Nat.xor_assoc]

theorem closed (i) : ∀ c < 4, mate i c < 4 := by
  intro c h
  exact (show ∀ a : Fin 3, ∀ b : Fin 4, mate a b.val < 4 by decide) i ⟨c,h⟩

theorem change (i) (c : ℕ) (h : c < 4) : mate i c ≠ c :=
  (show ∀ a : Fin 3, ∀ b : Fin 4, mate a b.val ≠ b.val by decide) i ⟨c,h⟩

def Live (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Finset V)) (g : V → ℕ) :=
  Paint G g ∧ (∀ y, g y < 4) ∧ (∀ y, y ∉ highs G → g y = 0) ∧
  ∀ U ∈ S, ListCol G U (lists G g)

abbrev Trace (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Finset V)) :=
  {g : V → ℕ // Live G S g}

noncomputable instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Finset V)) :
    Fintype (Trace G S) := by
  let f : Trace G S → V → Fin 4 := fun g v => ⟨g.val v,g.property.2.1 v⟩
  exact Fintype.ofInjective f (by
    intro x y e
    exact Subtype.ext (funext fun v => congrArg Fin.val (congrFun e v)))

noncomputable def fiber (i : Fin 3) (f : Trace G S) : Finset (Trace G S) :=
  univ.filter fun g => ∀ y, g.val y = f.val y ∨ g.val y = mate i (f.val y)

theorem apart {i j : Fin 3} (d : i ≠ j) :
    Separate (fiber (G := G) (S := S) i) (fiber j) := by
  intro a b x y ax ay bx by'
  apply Subtype.ext
  funext v
  have h : ∀ i j : Fin 3, i ≠ j → ∀ c e : Fin 4,
      (e.val = c.val ∨ e.val = mate i c.val) →
      (e.val = c.val ∨ e.val = mate j c.val) → c.val = e.val := by decide
  have same (k : Fin 3) (z : Trace G S) (p : z ∈ fiber k a) (q : z ∈ fiber k b) :
      b.val v = a.val v ∨ b.val v = mate k (a.val v) := by
    rcases (mem_filter.mp p).2 v with l|l <;>
      rcases (mem_filter.mp q).2 v with r|r
    · exact .inl (r.symm.trans l)
    · exact .inr (by rw [← l,r,inv k (b.val v)])
    · exact .inr (r.symm.trans l)
    exact .inl ((inv k).injective (r.symm.trans l))
  exact h i j d ⟨_,a.property.2.1 v⟩ ⟨_,b.property.2.1 v⟩ (same i x ax bx) (same j y ay by')

noncomputable def links (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℕ) (i : Fin 3) :=
  ((highs G) ×ˢ (highs G)).filter fun e =>
    G.Adj e.1 e.2 ∧ g e.1 < g e.2 ∧ g e.2 = mate i (g e.1)

noncomputable def dangers (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Finset V))
    (g : V → ℕ) (i : Fin 3) :=
  S.filter fun U => ∃ s, ¬ListCol G U (lists G (shift (mate i) g s))

noncomputable def extendBit (s : ↥(highs G) → Bool) (x : V) :=
  if m : x ∈ highs G then s ⟨x,m⟩ else false

omit [DecidableEq V] in
theorem applyLink (p : Paint G g) (i : Fin 3) {s : V → Bool}
    (h : ∀ e ∈ links G g i, s e.1 = s e.2) :
    Paint G (shift (mate i) g s) := by
  have sync (x) (m : x ∈ highs G) (y) (n : y ∈ highs G) (a : G.Adj x y)
      (e : g y = mate i (g x)) : s x = s y := by
    rcases lt_or_gt_of_ne (p.2 x m y n a) with u|u
    · exact h (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨m,n⟩,a,u,e⟩)
    exact (h (y,x) (mem_filter.mpr ⟨mem_product.mpr ⟨n,m⟩,a.symm,u,by
      dsimp; rw [e,inv i (g x)]⟩)).symm
  constructor
  · intro x m
    unfold shift
    split
    · exact closed i _ (p.1 x m)
    exact p.1 x m
  intro x m y n a
  unfold shift
  split <;> split
  · exact (inv i).injective.ne (p.2 x m y n a)
  · intro e
    have d := sync _ m _ n a e.symm
    grind
  · intro e
    have d := sync _ n _ m a.symm e
    grind
  exact p.2 x m y n a

theorem systems (cap : Cap G) (sub : S ⊆ pieces G) (i : Fin 3) (f : Trace G S) :
    ∃ good : Finset (↥(highs G) → Bool),
      2 ^ #(highs G) ≤ #good * 2 ^ (#(links G f.val i) + #(dangers G S f.val i)) ∧
      ∀ s : ↥(highs G) → Bool, (∀ x y, (∀ t ∈ good, t x = t y) → s x = s y) →
        Live G S (shift (mate i) f.val (extendBit s)) := by
  let L := links G f.val i
  let D := dangers G S f.val i
  let W := ↥(highs G)
  let E := ↥L ⊕ ↥D
  have lock (U : ↥D) : ∃ x y : W, ∀ s : V → Bool, s x.val = s y.val →
      ListCol G U.val (lists G (shift (mate i) f.val s)) := by
    obtain ⟨m,s,b⟩ := mem_filter.mp U.property
    rcases pieceProtect cap (sub m) (inv i) (closed i) f.property.2.1 (f.property.2.2.2 _ m)
      with a|⟨x,l,y,r,_,h⟩
    · exact (b (a s)).elim
    exact ⟨⟨x,l⟩,⟨y,r⟩,h⟩
  choose x y protect using lock
  let a : E → W := Sum.elim (fun e => ⟨e.val.1,(mem_product.mp (mem_filter.mp e.property).1).1⟩) x
  let b : E → W := Sum.elim (fun e => ⟨e.val.2,(mem_product.mp (mem_filter.mp e.property).1).2⟩) y
  let good := univ.filter (fun s : W → Bool => ∀ e, s (a e) = s (b e))
  have lift (s : W → Bool) (m : s ∈ good) :
      Live G S (shift (mate i) f.val (extendBit s)) := by
    have d := (mem_filter.mp m).2
    refine ⟨applyLink f.property.1 i ?_,?_,?_,?_⟩
    · intro e he
      have l := mem_product.mp (mem_filter.mp he).1
      simp only [extendBit,dite_eq_left l.1,dite_eq_left l.2]
      exact d (.inl ⟨e,he⟩)
    · intro v
      unfold shift
      split
      · exact closed i _ (f.property.2.1 v)
      exact f.property.2.1 v
    · intro v hv
      simp [shift,extendBit,hv,f.property.2.2.1 v hv]
    intro U mu
    by_contra h
    let u : ↥D := ⟨U,mem_filter.mpr ⟨mu,_,h⟩⟩
    apply h
    apply protect u
    simp only [extendBit,dite_eq_left (x u).property,dite_eq_left (y u).property]
    exact d (.inr u)
  have z := PairCount.room a b good (fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [W,E,Fintype.card_sum,Fintype.card_coe] at z
  refine ⟨good,z,fun s k => lift s (mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩)⟩
  exact k (a e) (b e) fun t m => (mem_filter.mp m).2 e

theorem switches (cap : Cap G) (sub : S ⊆ pieces G) (i : Fin 3) (f : Trace G S) :
    2 ^ #(highs G) ≤ #(fiber i f) *
      2 ^ (#(links G f.val i) + #(dangers G S f.val i)) := by
  obtain ⟨good,z,can⟩ := systems cap sub i f
  have lift (s) (m : s ∈ good) := can s (fun _ _ k => k s m)
  let code : ↥good → Trace G S :=
    fun s => ⟨_,lift s.val s.property⟩
  have bound : #good ≤ #(fiber i f) := by
    rw [← Fintype.card_coe good,← Fintype.card_coe (fiber i f)]
    refine Fintype.card_le_of_injective (fun s => (⟨code s,show code s ∈ fiber i f from
      mem_filter.mpr ⟨mem_univ _,fun v => by simp only [code,shift]; split <;> simp⟩⟩ : ↥(fiber i f))) ?_
    intro s t eq
    apply Subtype.ext
    funext v
    have u := congrFun (congrArg (fun r : ↥(fiber i f) => r.val.val) eq) v.val
    simp only [code,shift,extendBit,dite_eq_left v.property] at u
    have z := change i _ (f.property.2.1 v.val)
    split_ifs at u <;> grind
  exact z.trans (Nat.mul_le_mul_right _ bound)

/-- Adapted from TriRingEnds.blockedTree. The existing coloring of the
piece suffices to exclude five-cliques, with no hypothesis on high components. -/
theorem forcedTree (cap : Cap G) (good : ListCol G U (lists G g)) {f : V → ℕ} (m : U ∈ pieces G) (bad : ¬ListCol G U (lists G f)) :
    Tree G U ∧ ∀ x ∈ U, degIn G U x + degIn G (highs G) x = 4 := by
  obtain ⟨r,_,eq⟩ := mem_image.mp m
  have ne : U.Nonempty := eq ▸ (show (region G (bottom G) r).Nonempty from ⟨r,inRegion.mpr .refl⟩)
  have conn := (allBalanced m).conn
  have sz := fun x l => (available (f := f) cap m (x := x) l).1
  have deg (x) (l : x ∈ U) : degIn G U x + degIn G (highs G) x = 4 := by
    have e := (splitDegree m l).1
    have lo : G.degree x ≠ 5 := fun d => pieceLow m l (mem_filter.mpr ⟨mem_univ _,d⟩)
    have := cap x
    have t := le_of_not_gt fun n => bad (listCol_of_surplus conn sz l n)
    have a := le_card_sdiff ((anchors G (highs G) x).image f) (range 4)
    rw [card_range] at a
    have := card_image_le (s := anchors G (highs G) x) (f := f)
    unfold lists at t
    unfold degIn at *
    omega
  refine ⟨⟨ne,conn,?_,fun x l => by have := deg x l; omega,?_⟩,deg⟩
  · intro S sub t
    by_contra! n
    have a : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst S
      exact n.1 (by simp [CliqueOn])
    obtain ⟨g,u,v⟩ := listCol_sdiff conn sub a sz
    exact bad (glue u v (listCol_of_twoConn t n.1 n.2
      (fun _ h => card_left sub g (sz _ (sub h)))))

  intro R sub cl
  obtain ⟨a,l,k⟩ := good
  have inj : Set.InjOn a ↑R := fun x mx y my h =>
    by_contra fun n => k _ (sub mx) _ (sub my) (cl _ mx _ my n) h
  have c := card_le_card_of_injOn a (s := R) (t := range 4)
    (fun x mx => (mem_sdiff.mp (l _ (sub mx))).1) inj
  simpa using c

def cnt (H : Finset V) (g : V → ℕ) (c : ℕ) := #(H.filter fun y => g y = c)

omit [Fintype V] [DecidableEq V] in
theorem costs (H : Finset V) (col : ∀ y, g y < 4) (c) (mc : c < 4) :
    ∑ i : Fin 3, (cnt H g c + cnt H g (mate i c)) = #H + 2 * cnt H g c := by
  simp only [cnt,card_filter,← sum_add_distrib]
  rw [sum_comm,show #H = ∑ _ ∈ H, (1 : ℕ) by simp, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [Fin.sum_univ_three]
  have h : ∀ a b : Fin 4,
      ((if a.val = b.val then 1 else 0) + (if a.val = mate 0 b.val then 1 else 0)) +
      ((if a.val = b.val then 1 else 0) + (if a.val = mate 1 b.val then 1 else 0)) +
      ((if a.val = b.val then 1 else 0) + (if a.val = mate 2 b.val then 1 else 0)) =
      1 + 2*(if a.val = b.val then 1 else 0) := by decide
  exact h ⟨_,col y⟩ ⟨_,mc⟩

omit [Fintype V] [DecidableEq V] in
theorem cntSwap (H : Finset V) (g : V → ℕ) (c) (i : Fin 3) (s : V → Bool) :
    cnt H g c + cnt H g (mate i c) =
    cnt H (shift (mate i) g s) c + cnt H (shift (mate i) g s) (mate i c) := by
  simp only [cnt,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases m : s y = true
  · have h : mate i (g y) = c ↔ g y = mate i c :=
      ⟨fun u => by rw [← u, inv i (g y)],fun u => by rw [u, inv i c]⟩
    simp only [shift,m,ite_true,h,(inv i).injective.eq_iff,add_comm]
  simp [shift,m]

omit [Fintype V] [DecidableEq V] in
theorem cntOne (H : Finset V) (inj : Set.InjOn g ↑H) (c : ℕ) :
    cnt H g c = if c ∈ H.image g then 1 else 0 := by
  unfold cnt
  split
  next h =>
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    apply card_eq_one.mpr
    refine ⟨x,Finset.ext fun y => ?_⟩
    rw [mem_filter,mem_singleton]
    exact ⟨fun a => inj a.1 m a.2,by rintro rfl; exact ⟨m,rfl⟩⟩
  next h => exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y l =>
    h (mem_image.mpr ⟨y,mem_filter.mp l⟩))

/-- The two small pieces cannot be endangered on all three pairings. -/
theorem allThree (cap : Cap G) (m : U ∈ pieces G) (col : ∀ y, g y < 4)
    (good : ListCol G U (lists G g))
    (all : ∀ i, ∃ s, ¬ListCol G U (lists G (shift (mate i) g s))) :
    6 ≤ boundaryCount G U := by
  choose s h using all
  let f := fun i => shift (mate i) g (s i)
  let H := fun x => anchors G (highs G) x
  obtain ⟨K,d⟩ := forcedTree cap good m (h 0)
  have bill : LowEdge.cost G U ≤ boundaryCount G U := sum_le_sum fun x l => by have := d x l; omega
  by_contra! small
  obtain ⟨cl,n⟩ := K.lower.2 (by omega)
  have t : TwoConnOn G U := by
    refine ⟨K.conn,fun v _ x a y b => ?_⟩
    by_cases u : x = y
    · subst y; exact .refl
    exact .tail .refl ⟨cl _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) u,b⟩
  have data (i) : ∃ R, ∀ x ∈ U, lists G (f i) x = R ∧ degIn G U x = R.card :=
    lists_equal t K.ne (fun _ l => (available cap m l).1) (h i)
  choose R hr using data
  have read (x) (l : x ∈ U) (i) (c : ℕ) (a : c < 4) :
      cnt (H x) (f i) c = if c ∈ R i then 0 else 1 := by
    have z := hr i x l
    have inj := (available (f := f i) cap m l).2 (by rw [z.1,z.2])
    rw [cntOne _ inj,← z.1]
    simp only [lists,mem_sdiff,mem_range,a,true_and]
    split_ifs <;> grind
  have same (x) (l : x ∈ U) (c : ℕ) (a : c < 4) :
      5 - #U + 2 * cnt (H x) g c =
       ∑ i, ((if c ∈ R i then 0 else 1) + if mate i c ∈ R i then 0 else 1) := by
    have card : #(H x) = 5 - #U := by
      have k := cl.degIn_add_one l
      have w := d x l
      change degIn G (highs G) x = _
      omega
    rw [← card,← costs _ col c a]
    apply sum_congr rfl
    intro i _
    rw [cntSwap _ _ _ i (s i),← read x l i c a,← read x l i _ (closed i _ a)]
  obtain ⟨u,l,r⟩ := good
  have co (x) (m : x ∈ U) : u x < 4 := mem_range.mp (mem_sdiff.mp (l x m)).1
  have zero (x) (m : x ∈ U) : cnt (H x) g (u x) = 0 := by
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y h =>
      (mem_sdiff.mp (l _ m)).2 (mem_image.mpr ⟨y,mem_filter.mp h⟩))
  obtain ⟨x,mx⟩ := K.ne
  rcases n with one|four
  · have empty (i) : R i = ∅ := card_eq_zero.mp
      (by have := cl.degIn_add_one mx; have := (hr i x mx).2; omega)
    have v := same x mx _ (co x mx)
    simp [one,zero x mx,empty] at v
  have cover : U.image u = range 4 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c h
      obtain ⟨y,my,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (co _ my)
    rw [card_range,card_image_iff.mpr (show Set.InjOn u ↑U from
      fun y my z mz e => by_contra fun n => r _ my _ mz (cl _ my _ mz n) e),four]
  have pos : 0 < #(H x) := by
    change 0 < degIn G (highs G) x
    have := cl.degIn_add_one mx
    have := d x mx
    omega
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨y,my,e⟩ := mem_image.mp (show g b ∈ U.image u from cover ▸ mem_range.mpr (col b))
  have v := (same x mx _ (co y my)).trans (same y my _ (co y my)).symm
  have p : 0 < cnt (H x) g (u y) := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,e.symm⟩⟩
  have := zero y my
  omega

theorem external (cap : Cap G) (sub : S ⊆ pieces G) (f : Trace G S) :
    2 * ∑ i, #(dangers G S f.val i) ≤ ∑ U ∈ S, boundaryCount G U := by
  unfold dangers
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro U m
  let D := fun i => ∃ s, ¬ListCol G U (lists G (shift (mate i) f.val s))
  change 2 * (∑ i : Fin 3, if D i then 1 else 0) ≤ _
  by_cases all : ∀ i, D i
  · simpa [all] using allThree cap (sub m) f.property.2.1 (f.property.2.2.2 _ m) all
  by_cases j : ∃ i, D i
  · obtain ⟨i,s,h⟩ := j
    obtain ⟨K,d⟩ := forcedTree cap (f.property.2.2.2 _ m) (sub m) h
    have bill : LowEdge.cost G U ≤ boundaryCount G U := sum_le_sum fun x l => by have := d x l; omega
    have lt : ¬(D 0 ∧ D 1 ∧ D 2) := by
      rintro ⟨a,b,c⟩
      apply all
      intro i
      fin_cases i <;> assumption
    rw [Fin.sum_univ_three]
    have := K.lower.1
    split_ifs <;> grind
  push Not at j
  simp [j]

omit [DecidableEq V] in
theorem internal (col : ∀ y, g y < 4) :
    2 * ∑ i, #(links G g i) ≤ ∑ x ∈ highs G, degIn G (highs G) x := by
  let H := highs G
  let l (x y : V) := if G.Adj x y ∧ g x < g y then 1 else 0
  have one : (∑ i, #(links G g i)) ≤ ∑ x ∈ H, ∑ y ∈ H, l x y := by
    unfold links
    simp only [card_filter,sum_product]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    by_cases h : G.Adj x y ∧ g x < g y
    · have u : ∀ a b : Fin 4,
          (if b.val = mate 0 a.val then 1 else 0) + (if b.val = mate 1 a.val then 1 else 0) +
          (if b.val = mate 2 a.val then 1 else 0) ≤ 1 := by decide
      simp only [Fin.sum_univ_three,l,h,true_and,ite_true]
      exact u ⟨_,col x⟩ ⟨_,col y⟩
    simp [l,← and_assoc,h]
  have two : (∑ x ∈ H, ∑ y ∈ H, l x y) + (∑ y ∈ H, ∑ x ∈ H, l y x) ≤
      ∑ x ∈ H, degIn G H x := by
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← sum_add_distrib,degIn,anchors,card_filter]
    apply sum_le_sum
    intro y _
    simp only [l,show G.Adj y x ↔ G.Adj x y from G.adj_comm _ _]
    split_ifs <;> grind
  rw [two_mul]
  exact (Nat.add_le_add one one).trans two

theorem abundant (cap : Cap G) (sub : S ⊆ pieces G) (ne : Nonempty (Trace G S))
    {D : ℕ} (cost :
      (∑ x ∈ highs G, degIn G (highs G) x) + (∑ U ∈ S, boundaryCount G U) + D ≤ 6 * #(highs G)) :
    2 ^ D ≤ Fintype.card (Trace G S) ^ 3 := by
  apply traceBound (h := #(highs G)) (fiber 0) (fiber 1) (fiber 2)
    (apart (by decide)) (apart (by decide)) (apart (by decide))
  intro f
  refine ⟨_,_,_,?_,switches cap sub 0 f,switches cap sub 1 f,switches cap sub 2 f⟩
  have a := internal (G := G) f.property.2.1
  have b := external cap sub f
  rw [Fin.sum_univ_three] at a b
  omega

theorem incidence (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x ∈ highs G, degIn G (highs G) x) + (∑ U ∈ pieces G, boundaryCount G U) ≤
      5 * #(highs G) := by
  let L := (pieces G).biUnion id
  have dis : Disjoint (highs G) L := by
    apply Finset.disjoint_left.mpr
    intro x mx m
    obtain ⟨U,h,l⟩ := mem_biUnion.mp m
    exact (mem_sdiff.mp (splitDegree h l).2).2 mx
  have rev : (∑ U ∈ pieces G, boundaryCount G U) = ∑ x ∈ highs G, degIn G L x := by
    change (∑ U ∈ pieces G, ∑ x ∈ id U, degIn G (highs G) x) = _
    rw [← sum_biUnion (piecesDisjoint (G := G) (L₀ := pieces G) (Subset.refl _))]
    simp only [degIn,anchors,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun y _ => by simp only [G.adj_comm y x]
  rw [rev,← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x m
  rw [← degIn_union dis]
  exact (degIn_mono (subset_univ _) x).trans (by rw [degIn_univ,(mem_filter.mp m).2])

theorem highCount (cap : Cap G) (ne : Nonempty (Trace G (pieces G))) :
    2 ^ #(highs G) ≤ Fintype.card (Trace G (pieces G)) ^ 3 :=
  abundant cap (Subset.refl _) ne (by have := incidence G; omega)

theorem privateCount (cap : Cap G) (m : U ∈ pieces G)
    (ne : Nonempty (Trace G ((pieces G).erase U))) :
    2 ^ (#(highs G) + boundaryCount G U) ≤ Fintype.card (Trace G ((pieces G).erase U)) ^ 3 := by
  apply abundant cap (erase_subset ..) ne
  have h := incidence G
  rw [← add_sum_erase _ _ m] at h
  omega

theorem witness {D : Finset V} (h : ColOn G D 4) (hi : highs G ⊆ D)
    (lo : ∀ U ∈ S, U ⊆ D) : Nonempty (Trace G S) := by
  obtain ⟨f,l,r⟩ := h
  let g x := if x ∈ highs G then f x else 0
  have u (x) (m : x ∈ highs G) : g x = f x := ite_eq_left m
  have c (x) : g x < 4 := by
    by_cases m : x ∈ highs G
    · rw [u x m]; exact l _ (hi m)
    simp [g,m]
  refine ⟨⟨g,⟨fun x _ => c x,?_⟩,c,fun x m => by simp [g,m],?_⟩⟩
  · intro x m y n
    rw [u _ m,u _ n]
    exact r _ (hi m) _ (hi n)
  intro U m
  refine ⟨f,?_,fun x a y b => r _ (lo U m a) _ (lo U m b)⟩
  intro x a
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (l _ (lo U m a)),?_⟩
  intro z
  obtain ⟨y,my,e⟩ := mem_image.mp z
  obtain ⟨n,b⟩ := mem_anchors.mp my
  exact r _ (lo U m a) _ (hi n) b (e.symm.trans (u y n))

theorem projected (cap : Cap G) (h : G.Colorable 4) :
    2 ^ #(highs G) ≤ Fintype.card (Trace G (pieces G)) ^ 3 :=
  highCount cap (witness ((colOn_univ_iff G 4).mpr h) (subset_univ _)
    (fun _ _ => subset_univ _))

theorem afterDeletion (cap : Cap G) (h : Crit G 4 univ) (m : U ∈ pieces G) :
    2 ^ (#(highs G) + boundaryCount G U) ≤ Fintype.card (Trace G ((pieces G).erase U)) ^ 3 ∧
    ∀ f : Trace G ((pieces G).erase U), ¬ListCol G U (lists G f.val) := by
  have ne : U.Nonempty := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp m
    exact ⟨r,inRegion.mpr .refl⟩
  obtain ⟨x,mx⟩ := ne
  constructor
  · apply privateCount cap m
    apply witness (h.2 x (mem_univ _))
    · intro y my
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (splitDegree m mx).2).2 (e ▸ my),mem_univ _⟩
    intro W l y my
    obtain ⟨d,b⟩ := mem_erase.mp l
    have dis : Disjoint W U := piecesDisjoint (G := G) (L₀ := pieces G) (Subset.refl _) b m d
    exact mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp dis my (e.symm ▸ mx),mem_univ _⟩
  intro f b
  apply h.1
  apply (colOn_univ_iff G 4).mpr
  apply finish f.property.1
  intro W l
  by_cases e : W = U
  · subst W; exact b
  exact f.property.2.2.2 _ (mem_erase.mpr ⟨e,l⟩)

/-- The equal columns of the switch table partition the highs.
Every union of parts is a legal simultaneous exchange. -/
theorem parts {W : Type} [Fintype W] (good : Finset (W → Bool)) :
    ∃ k : ℕ, ∃ part : W → Fin k, Surjective part ∧ #good ≤ 2 ^ k ∧
      ∀ x y, (∀ t ∈ good, t x = t y) → part x = part y := by
  let c := fun x : W => fun t : ↥good => t.val x
  let P := univ.image c
  let p : W → ↥P := fun x => ⟨c x,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Surjective p := by
    rintro ⟨u,mu⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp mu
    exact ⟨x,rfl⟩
  let r := Fintype.equivFin ↥P
  refine ⟨_,r ∘ p,r.surjective.comp onto,?_,?_⟩
  · let enc := fun t : ↥good => fun a : ↥P => a.val t
    have e : Injective enc := by
      intro s t h
      exact Subtype.ext (funext fun x => congrFun h (p x))
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc e
  intro x y h
  exact congrArg r (Subtype.ext (funext fun t => h t.val t.property))

theorem simultaneous (cap : Cap G) (sub : S ⊆ pieces G) (f : Trace G S)
    {D : ℕ} (cost :
      (∑ x ∈ highs G, degIn G (highs G) x) + (∑ U ∈ S, boundaryCount G U) + D ≤ 6 * #(highs G)) :
    ∃ k : Fin 3 → ℕ, D ≤ 2 * ∑ i, k i ∧
    ∀ i, ∃ part : ↥(highs G) → Fin (k i), Surjective part ∧
      ∀ s : Fin (k i) → Bool, Live G S (shift (mate i) f.val (extendBit (s ∘ part))) := by
  choose good sz live using fun i => systems cap sub i f
  choose k part onto card eq using fun i => parts (good i)
  refine ⟨k,?_,fun i => ⟨part i,onto i,fun s =>
    live i _ (fun x y h => congrArg s (eq i x y h))⟩⟩
  have u (i) : #(highs G) ≤ k i + (#(links G f.val i) + #(dangers G S f.val i)) := by
    apply (Nat.pow_le_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (sz i).trans (Nat.mul_le_mul_right _ (card i))
  have a := internal (G := G) f.property.2.1
  have b := external cap sub f
  rw [Fin.sum_univ_three] at a b ⊢
  have := u 0
  have := u 1
  have := u 2
  omega

theorem smallMove (cap : Cap G) (m : U ∈ pieces G) (pos : 0 < boundaryCount G U)
    (f : Trace G ((pieces G).erase U)) :
    ∃ i, ∃ g ∈ fiber i f, 0 < #((highs G).filter fun x => g.val x ≠ f.val x) ∧
      #((highs G).filter fun x => g.val x ≠ f.val x) ≤ 5 := by
  obtain ⟨k,large,valid⟩ := simultaneous cap (erase_subset U (pieces G)) f
    (D := #(highs G) + boundaryCount G U) (by
      have h := incidence G
      rw [← add_sum_erase _ _ m] at h
      omega)
  obtain ⟨i,big⟩ : ∃ i, #(highs G) < 6 * k i := by
    by_contra! n
    rw [Fin.sum_univ_three] at large
    have := n 0
    have := n 1
    have := n 2
    omega
  obtain ⟨p,onto,can⟩ := valid i
  obtain ⟨j,small⟩ : ∃ j, #(univ.filter fun x => p x = j) ≤ 5 := by
    by_contra! h
    have l := sum_le_sum (s := univ) fun j _ => show 6 ≤ #(univ.filter fun x => p x = j) from h j
    rw [sum_card_fiberwise_eq_card_filter, sum_const] at l
    simp at l
    omega
  let s := fun t => decide (t = j)
  let g : Trace G ((pieces G).erase U) := ⟨_,can s⟩
  refine ⟨i,g,mem_filter.mpr ⟨mem_univ _,fun x => by simp only [g,shift]; split <;> simp⟩,?_⟩
  let F := (univ.filter fun x => p x = j)
  have eq : (highs G).filter (fun x => g.val x ≠ f.val x) = F.image Subtype.val := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨l,r⟩
      refine mem_image.mpr ⟨⟨x,l⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      by_contra h
      simp [g,shift,extendBit,l,s,h] at r
    intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    refine ⟨y.property,?_⟩
    simpa [g,shift,extendBit,y.property,s,(mem_filter.mp m).2] using change i _ (f.property.2.1 y.val)
  rw [eq]
  obtain ⟨y,hy⟩ := onto j
  exact ⟨card_pos.mpr ⟨y.val,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩,
    card_image_le.trans small⟩

end Reopen.Door.Clear.Tri.Signed.Binary
open Reopen.Door.Clear.Tri.Signed.Binary
#print axioms switches
#print axioms projected
#print axioms afterDeletion
#print axioms simultaneous
#print axioms smallMove
