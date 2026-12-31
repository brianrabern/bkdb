import OutsideColours

/-! # A single pair of components serves every separated candidate -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition ThreeEdges.Palette
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R A : Finset V} {c : V → ℕ} {a b m : ℕ} {x y z : V}

omit [DecidableRel G.Adj] in
/-- If a path changes components, it must use the one added link.
The two components at its ends identify the link after contraction. -/
theorem project_link (conn : ConnOn G D) (L : V → Finset V)
    (same : ∀ i ∈ R, ∀ j ∈ R, G.Adj i j → L i = L j)
    {t : Finset V → ℕ} {u v : Finset V → V}
    (path : ReflTransGen (Step G R D c t a b u v) y z) :
    L y = L z ∨ ({L y,L z} : Finset (Finset V)) = {L (u D), L (v D)} := by
  have step (i j) (e : Step G R D c t a b u v i j) :
      L i = L j ∨ (L i = L (u D) ∧ L j = L (v D)) ∨ (L i = L (v D) ∧ L j = L (u D)) := by
    rcases e with ⟨h,k,g,_⟩|⟨C,f,_,_,q⟩
    · exact .inl (same i h j k g)
    obtain ⟨w,h⟩ := f.nonempty
    have eq : C = D := Subset.antisymm f.sub fun l m => f.contains h (conn w (f.sub h) l m)
    subst C
    right
    grind
  have walk : L y = L z ∨ (L y = L (u D) ∧ L z = L (v D)) ∨ (L y = L (v D) ∧ L z = L (u D)) := by
    induction path with
    | refl => exact .inl rfl
    | tail _ e ih => have := step _ _ e; grind
  rcases walk with e|⟨i,j⟩|⟨i,j⟩
  · exact .inl e
  · right; rw [i,j]
  right; rw [i,j,pair_comm]

/-- The component carrying the triple, with at most two contacts elsewhere. -/
structure Slot (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x : V)
    (A : Finset V) : Prop where
  comp : Component G R A
  left : degIn G A x ≤ 3
  right : degIn G (R \ A) x ≤ 2

def Serves (G : SimpleGraph V) (R : Finset V) (c : V → ℕ) (m : ℕ)
    (E : Finset (Finset V)) (x : V) (A : Finset V) : Prop :=
  ∃ W, Component G R W ∧ A ≠ W ∧ E = {A,W} ∧ ∃ z ∈ W, G.Adj x z ∧ c z = m

theorem Slot.sep (h : Slot G R x A) :
    ∀ y ∈ A, ∀ z ∈ R \ A, ¬ G.Adj y z :=
  fun y i z j e => (mem_sdiff.mp j).2 (h.comp.closed y i z (mem_sdiff.mp j).1 e)

theorem Serves.hit {E} (h : Serves G R c m E x A) (f : Component G R A) :
    m ∈ (anchors G (R \ A) x).image c := by
  obtain ⟨W,g,n,_,z,j,e,k⟩ := h
  exact mem_image.mpr ⟨z,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨g.sub j,fun a => n (f.unique g a j)⟩,e⟩,k⟩

/-- Seeing a second colour off the triple leaves room for exactly one
contact in the missing colour, so the pair is determined. -/
theorem Slot.pinned (h : Slot G R x A) {E F} (i : Serves G R c m E x A)
    (j : Serves G R c m F x A) (n : a ≠ m) (k : a ∈ (anchors G (R \ A) x).image c) :
    E = F := by
  obtain ⟨W,f,p,rfl,y,l,e,b⟩ := i
  obtain ⟨U,g,q,rfl,z,t,d,r⟩ := j
  have m₁ : y ∈ anchors G (R \ A) x :=
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨f.sub l,fun u => p (h.comp.unique f u l)⟩,e⟩
  have m₂ : z ∈ anchors G (R \ A) x :=
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨g.sub t,fun u => q (h.comp.unique g u t)⟩,d⟩
  obtain ⟨w,m₃,s⟩ := mem_image.mp k
  have eq : y = z := by
    by_contra ne
    have u := card_le_card (show ({w,y,z} : Finset V) ⊆ anchors G (R \ A) x from
      insert_subset m₃ (insert_subset m₁ (singleton_subset_iff.mpr m₂)))
    rw [card_insert_of_notMem (by simp; grind),card_pair ne] at u
    exact (by decide : ¬ 2 + 1 ≤ 2) (u.trans h.right)
  subst z
  rw [f.unique g l t]


/-- Among the three possible partners of m, each slot can exclude at
most one. If it excludes one it fixes the component pair uniquely. -/
theorem synchronize (X : V → Prop) (hm : m < 4)
    (links : ∀ a < 4, a ≠ m → ∃ E, ∀ x, X x → ∀ A, Slot G R x A →
      a ∉ (anchors G (R \ A) x).image c → Serves G R c m E x A) :
    ∃ E, ∀ x, X x → ∀ A, Slot G R x A → Serves G R c m E x A := by
  let U := (range 4).erase m
  have size : U.card = 3 := by
    unfold U
    rw [card_erase_of_mem (mem_range.mpr hm),card_range]
  let Q (x : V) A := (anchors G (R \ A) x).image c
  have small (x) (A) (h : Slot G R x A) : (Q x A).card ≤ 2 := card_image_le.trans h.right
  have hit (x) (i : X x) (A) (h : Slot G R x A) :
      ∃ E, Serves G R c m E x A := by
    obtain ⟨a,j,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (Q x A).card < U.card from (small x A h).trans_lt (by omega))
    obtain ⟨l,k⟩ := mem_erase.mp j
    obtain ⟨E,e⟩ := links a (mem_range.mp k) l
    exact ⟨E,e x i A h n⟩
  have few (x) (i : X x) (A) (h : Slot G R x A) : ((Q x A).erase m).card ≤ 1 := by
    obtain ⟨_,k⟩ := hit x i A h
    rw [card_erase_of_mem (show m ∈ Q x A from k.hit h.comp)]
    have := small x A h
    omega
  by_cases pin : ∃ x, X x ∧ ∃ A, Slot G R x A ∧ ∃ a ∈ Q x A, a ≠ m
  · obtain ⟨x,i,A,h,a,k,n⟩ := pin
    obtain ⟨E,t⟩ := hit x i A h
    refine ⟨E,fun y j B g => ?_⟩
    have bound := (card_union_le _ _).trans (Nat.add_le_add (few x i A h) (few y j B g))
    obtain ⟨b,l,off⟩ := exists_mem_notMem_of_card_lt_card
      (bound.trans_lt (show 1+1 < U.card by omega))
    obtain ⟨ne,r⟩ := mem_erase.mp l
    obtain ⟨F,u⟩ := links b (mem_range.mp r) ne
    have s := u x i A h (fun v => off (mem_union_left _ (mem_erase.mpr ⟨ne,v⟩)))
    rw [h.pinned t s n k]
    exact u y j B g (fun v => off (mem_union_right _ (mem_erase.mpr ⟨ne,v⟩)))
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨n,k⟩ := mem_erase.mp h
  obtain ⟨E,g⟩ := links a (mem_range.mp k) n
  exact ⟨E,fun x i A f => g x i A f fun j => pin ⟨x,i,A,f,a,j,n⟩⟩

end ThreeEdges.Boundary.Links
