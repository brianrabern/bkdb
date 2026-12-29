import OneArrow

/-! # Spending two tails on an agreement

A single vertex may point at one other vertex. Two nonadjacent
vertices may instead pool their allowances and take the same colour.
The only obstruction is a five-clique on the images of six vertices.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V}

private theorem triples (two : ∀ x ∈ H, degIn G H x = 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y) :
    3 ∣ H.card := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl|⟨x,a⟩
    · simp
    let T := insert x (anchors G H x)
    have sub : T ⊆ H := insert_subset a (filter_subset ..)
    have num : T.card = 3 := by
      rw [show T = insert x (anchors G H x) from rfl,card_insert_of_notMem
        (fun h => (mem_anchors.mp h).2.ne rfl)]
      exact congrArg Nat.succ (two x a)
    have rest (y) (b : y ∈ H \ T) : degIn G (H \ T) y = 2 := by
      obtain ⟨i,n⟩ := mem_sdiff.mp b
      apply le_antisymm ((degIn_mono sdiff_subset _).trans (two y i).le)
      rw [← two y i]
      apply card_le_card
      intro z h
      obtain ⟨k,e⟩ := mem_anchors.mp h
      refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨k,?_⟩,e⟩
      intro u
      apply n
      refine mem_insert_of_mem (mem_anchors.mpr ⟨i,?_⟩)
      rcases mem_insert.mp u with rfl|t
      · exact e.symm
      exact join _ a _ i _ k (by rintro rfl; exact n (mem_insert_self ..))
        (mem_anchors.mp t).2 e
    have sum := card_sdiff_add_card_eq_card sub
    have step := ih (H \ T) (ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨x,a,fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)⟩)
      rest (fun u i v j w k => join u (sdiff_subset i) v (sdiff_subset j) w (sdiff_subset k))
    omega

def bucket (H : Finset V) (p : V → V) (x : V) := H.filter fun i => p i = x
def liftSet (H : Finset V) (p : V → V) (W : Finset V) := H.filter fun i => p i ∈ W

def base (G : SimpleGraph V) (H : Finset V) (p : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i ∈ bucket H p x, ∃ j ∈ bucket H p y, G.Adj i j
  symm := by
    constructor
    rintro x y ⟨n,i,a,j,b,e⟩
    exact ⟨n.symm,j,b,i,a,e.symm⟩
  loopless := by constructor; rintro x ⟨n,_⟩; exact n rfl

variable {p f : V → V} {W : Finset V}

private theorem fibres (w : V → ℕ) :
    ∑ x ∈ W, ∑ i ∈ bucket H p x, w i = ∑ i ∈ liftSet H p W, w i := by
  have eq (x) (h : x ∈ W) :
      bucket H p x = (liftSet H p W).filter fun i => p i = x := by
    ext i
    simp only [bucket,liftSet,mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a,b.symm ▸ h⟩,b⟩,fun ⟨a,b⟩ => ⟨a.1,b⟩⟩
  simp_rw [show (∑ i ∈ liftSet H p W, w i) =
      ∑ x ∈ W, ∑ i ∈ (liftSet H p W).filter (fun i => p i = x), w i from
    (sum_fiberwise_of_maps_to (fun i (h : i ∈ liftSet H p W) => (mem_filter.mp h).2) w).symm]
  exact sum_congr rfl fun x h => by rw [eq x h]

/-- A pair may not also send an arrow. Arrows to the same vertex do nothing. -/
def Budget (H : Finset V) (p f : V → V) : Prop :=
  ∀ x ∈ H.image p, (bucket H p x).card ≤ 2 ∧ ((bucket H p x).card = 2 → f x = x)

def Trap (G : SimpleGraph V) (H : Finset V) (p f : V → V) (W : Finset V) :=
  W ⊆ H.image p ∧ W.card = 5 ∧ (liftSet H p W).card = 6 ∧
    CliqueOn (extra (base G H p) f) W


private theorem base_cost (x : V) :
    degIn (base G H p) W x ≤ ∑ i ∈ bucket H p x, degIn G (liftSet H p W) i := by
  classical
  let N := fun i => (anchors G (liftSet H p W) i).image p
  have sub : anchors (base G H p) W x ⊆ (bucket H p x).biUnion N := by
    intro y h
    obtain ⟨a,_,i,b,j,c,e⟩ := mem_anchors.mp h
    obtain ⟨k,r⟩ := mem_filter.mp c
    exact mem_biUnion.mpr ⟨i,b,mem_image.mpr
      ⟨j,mem_anchors.mpr ⟨mem_filter.mpr ⟨k,r.symm ▸ a⟩,e⟩,r⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

private theorem cost {F : SimpleGraph V} [DecidableRel F.Adj] (sub : W ⊆ H.image p)
    (budget : Budget H p f) (le : F ≤ extra (base G H p) f) :
    ∑ x ∈ W, degIn F W x ≤ (∑ i ∈ liftSet H p W, degIn G (liftSet H p W) i) +
      2 * (2 * W.card - (liftSet H p W).card) := by
  classical
  let J := base G H p
  let r := fun x => 2 - (bucket H p x).card
  let I := fun x => W.filter fun y => f y ≠ y ∧ f y = x
  have room (x) (a : x ∈ W) (n : f x ≠ x) : 1 ≤ r x := by
    obtain ⟨b,k⟩ := budget x (sub a)
    have := mt k n
    unfold r
    omega
  have inc (x) (a : x ∈ W) :
      degIn F W x ≤ degIn J W x + r x + (I x).card := by
    let O := if f x = x then (∅ : Finset V) else {f x}
    have out : O.card ≤ r x := by
      unfold O
      split
      · simp
      next n => simpa using room x a n
    have b : anchors F W x ⊆ anchors J W x ∪ O ∪ I x := by
      intro y k
      obtain ⟨i,e⟩ := mem_anchors.mp k
      rcases le e with g|⟨n,h|h⟩
      · exact mem_union_left _ (mem_union_left _ (mem_anchors.mpr ⟨i,g⟩))
      · exact mem_union_left _ (mem_union_right _ (by simp [O,h,n.symm]))
      exact mem_union_right _ (mem_filter.mpr ⟨i,by rw [h]; exact n,h⟩)
    exact (card_le_card b).trans ((card_union_le ..).trans
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left out _)) _))
  have total : ∑ x ∈ W, (I x).card ≤ ∑ x ∈ W, r x := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y b
    by_cases n : f y = y
    · simp [n]
    simp only [Ne, n, not_false_eq_true, true_and, sum_ite_eq]
    split
    · exact room y b n
    exact Nat.zero_le _
  have used : ∑ x ∈ W, r x = 2 * W.card - (liftSet H p W).card := by
    unfold r
    rw [sum_tsub_distrib W (fun x a => (budget x (sub a)).1),sum_const,smul_eq_mul,mul_comm]
    have t := fibres (W := W) (H := H) (p := p) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at t
    rw [t]
  have b : ∑ x ∈ W, degIn J W x ≤ ∑ i ∈ liftSet H p W, degIn G (liftSet H p W) i := by
    rw [← fibres]
    exact sum_le_sum fun x _ => base_cost x
  have t := sum_le_sum inc
  rw [sum_add_distrib,sum_add_distrib] at t
  omega


def singles (H : Finset V) (p : V → V) (W : Finset V) :=
  W.filter fun x => (bucket H p x).card = 1

theorem split_count (sub : W ⊆ H.image p) (budget : Budget H p f) :
    (liftSet H p W).card + (singles H p W).card = 2 * W.card := by
  have t := fibres (W := W) (H := H) (p := p) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at t
  rw [← t,singles,card_filter,← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x a
  obtain ⟨i,h,e⟩ := mem_image.mp (sub a)
  have pos : 0 < (bucket H p x).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨h,e⟩⟩
  have := (budget x (sub a)).1
  split <;> omega

/-- Every singleton in a five must receive an arrow from a different singleton. -/
theorem receive (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (budget : Budget H p f) (sub : W ⊆ H.image p) (size : W.card = 5)
    (cl : CliqueOn (extra (base G H p) f) W) {x} (a : x ∈ singles H p W) :
    ∃ y ∈ singles H p W, y ≠ x ∧ f y = x ∧ f x ≠ y := by
  classical
  obtain ⟨i,k⟩ := mem_filter.mp a
  by_contra! no
  have inc : anchors (extra (base G H p) f) W x ⊆ insert (f x) (anchors (base G H p) W x) := by
    intro y h
    obtain ⟨j,e⟩ := mem_anchors.mp h
    rcases e with old|⟨n,r|r⟩
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨j,old⟩)
    · exact mem_insert.mpr (.inl r.symm)
    obtain ⟨l,b⟩ := budget _ (sub j)
    obtain ⟨z,m,u⟩ := mem_image.mp (sub j)
    have pos : 0 < (bucket H p y).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨m,u⟩⟩
    have ne : (bucket H p y).card ≠ 2 := fun v => n (r.symm.trans (b v))
    exact mem_insert.mpr (.inl (no y (mem_filter.mpr ⟨j,by omega⟩) n.symm r).symm)
  have b : degIn (base G H p) W x ≤ 2 := by
    apply (base_cost _).trans
    obtain ⟨z,h⟩ := card_eq_one.mp k
    have zh : z ∈ bucket H p x := h.symm ▸ mem_singleton_self _
    rw [h,sum_singleton]
    exact (degIn_mono (show liftSet H p W ⊆ H from filter_subset ..) _).trans
      (two z (mem_filter.mp zh).1)
  have u : degIn (extra (base G H p) f) W x ≤ degIn (base G H p) W x + 1 :=
    (card_le_card inc).trans (card_insert_le ..)
  have t := cl.degIn_add_one i
  omega

theorem obstruction [Fintype V] (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (budget : Budget H p f) (no : ¬ ColOn (extra (base G H p) f) (H.image p) 4) :
    ∃ W, Trap G H p f W ∧ (∀ i ∈ liftSet H p W, ∀ j ∈ H, G.Adj i j → p j ∈ W) := by
  classical
  obtain ⟨W,sub,F,le,h,_⟩ := exists_criticalOn no
  let T := liftSet H p W
  have ts : T ⊆ H := filter_subset ..
  have lo (x) (a : x ∈ W) : 4 ≤ degIn F W x := h.min_degree a
  have hi (x) (a : x ∈ T) : degIn G T x ≤ 2 := (degIn_mono ts _).trans (two x (ts a))
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  have t := cost sub budget le
  have count := split_count sub budget
  change T.card + (singles H p W).card = 2 * W.card at count
  change ∑ x ∈ W, degIn F W x ≤ (∑ x ∈ T, degIn G T x) + 2 * (2 * W.card - T.card) at t
  rw [sum_const,smul_eq_mul] at l u
  have reg := (sum_eq_sum_iff_of_le lo).mp (by rw [sum_const,smul_eq_mul]; omega)
  have old := (sum_eq_sum_iff_of_le hi).mp (by rw [sum_const,smul_eq_mul]; omega)
  have cl := h.crit.clique_of_degIn_le (by decide) (fun x a => (reg x a).ge)
  have size : W.card = 5 := cl.card_eq
  have clique : CliqueOn (extra (base G H p) f) W := fun _ a _ b n => le (cl.isClique a b n)
  have dvd := triples old (fun x a y b z c => join x (ts a) y (ts b) z (ts c))
  have few := card_le_card (show singles H p W ⊆ W from filter_subset ..)
  have closed (i) (a : i ∈ T) (j) (b : j ∈ H) (e : G.Adj i j) : p j ∈ W := by
    have inc : anchors G T i ⊆ anchors G H i :=
      fun y k => mem_anchors.mpr ⟨ts (mem_anchors.mp k).1,(mem_anchors.mp k).2⟩
    have eq := eq_of_subset_of_card_le inc ((two i (ts a)).trans (old i a).ge)
    have jh : j ∈ anchors G T i := eq.symm ▸ mem_anchors.mpr ⟨b,e⟩
    exact (mem_filter.mp (mem_anchors.mp jh).1).2
  refine ⟨W,⟨sub,size,?_,clique⟩,closed⟩
  change T.card = 6
  by_contra n
  have one : (singles H p W).card = 1 := by omega
  obtain ⟨x,e⟩ := card_eq_one.mp one
  obtain ⟨y,b,ne,_⟩ := receive two budget sub size clique (x := x) (e.symm ▸ mem_singleton_self _)
  exact ne (mem_singleton.mp (e ▸ b))


/-- No arrows are needed for arbitrary disjoint requests for equality. -/
theorem agreements [Fintype V] (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (pairs : ∀ x ∈ H.image p, (bucket H p x).card ≤ 2) :
    ColOn (extra (base G H p) id) (H.image p) 4 := by
  classical
  have budget : Budget H p id := fun x h => ⟨pairs x h,fun _ => rfl⟩
  by_contra no
  obtain ⟨W,⟨sub,size,six,cl⟩,_⟩ := obstruction two join budget no
  have t := split_count sub budget
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < (singles H p W).card by omega)
  obtain ⟨y,_,ne,eq,_⟩ := receive two budget sub size cl a
  exact ne eq

/-- A bad set forces all four singletons to receive distinct internal arrows. -/
theorem Trap.permutes {W : Finset V} (t : Trap G H p f W)
    (two : ∀ x ∈ H, degIn G H x ≤ 2) (budget : Budget H p f) :
    (singles H p W).card = 4 ∧ (singles H p W).image f = singles H p W ∧
      ∀ x ∈ singles H p W, f (f x) ≠ x := by
  obtain ⟨sub,size,six,cl⟩ := t
  have s := split_count sub budget
  have cover : singles H p W ⊆ (singles H p W).image f := by
    intro x a
    obtain ⟨y,b,_,e,_⟩ := receive two budget sub size cl a
    exact mem_image.mpr ⟨y,b,e⟩
  have eq := eq_of_subset_of_card_le cover card_image_le
  refine ⟨by omega,eq.symm,?_⟩
  intro x a e
  obtain ⟨y,b,_,g,n⟩ := receive two budget sub size cl a
  have fa : f x ∈ singles H p W := eq.ge (mem_image_of_mem _ a)
  exact n (card_image_iff.mp (congrArg card eq.symm) fa b (e.trans g.symm))


/-- Paired arrows from adjacent singletons to a common head cannot
appear in the four-cycle of an obstruction. -/
theorem companions [Fintype V] (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (budget : Budget H p f)
    (mate : ∀ x ∈ H.image p, f x ≠ x →
      ∃ i ∈ bucket H p x, ∃ j ∈ H, G.Adj i j ∧ p j ≠ x ∧
        (bucket H p (p j)).card = 1 ∧ f (p j) = f x) :
    ColOn (extra (base G H p) f) (H.image p) 4 := by
  classical
  by_contra no
  obtain ⟨W,t,closed⟩ := obstruction two join budget no
  obtain ⟨size,eq,moves⟩ := t.permutes two budget
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < (singles H p W).card by omega)
  have xw := (mem_filter.mp a).1
  have ne : f x ≠ x := fun e => moves x a ((congrArg f e).trans e)
  obtain ⟨i,b,j,c,edge,n,k,s⟩ := mate _ (t.1 xw) ne
  obtain ⟨u,v⟩ := mem_filter.mp b
  have jw := closed i (mem_filter.mpr ⟨u,v.symm ▸ xw⟩) j c edge
  have js : p j ∈ singles H p W := mem_filter.mpr ⟨jw,k⟩
  exact n (card_image_iff.mp (congrArg card eq) js a s)

end ThreeEdges.Arrows
