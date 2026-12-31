import BoundaryLeaf

/-! # The three branches at a low leaf must diverge -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

theorem forced_trial (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (e : Passage G S U P x) (hit : Responsive G U x) (path : Avoiding G S P U D)
    (col : FourOn G (S \ D) c) :
    ∃ a < 4, c x ≠ a ∧ ¬ListCol G P (palette G Hh (update c x a)) := by
  obtain ⟨f,w,t⟩ := transport crit two e.right path col
  have b : Base G S U := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  have i := (mem_filter.mp e.port).1
  obtain ⟨a,n,q⟩ := b.choice w i
  have h := q.bound _ i
  rw [update_self] at h
  obtain ⟨g,r,z⟩ := e.move crit w hit n q
  rw [t _ e.other] at n
  refine ⟨a,h,n,?_⟩
  rintro ⟨l,m,k⟩
  have rest : ListCol G P (residual G S P g) := by
    refine ⟨l,fun v j => ?_,k⟩
    obtain ⟨u,o⟩ := mem_sdiff.mp (m _ j)
    refine mem_sdiff.mpr ⟨u,?_⟩
    intro p
    obtain ⟨y,n',eq⟩ := mem_image.mp p
    obtain ⟨p',d⟩ := mem_anchors.mp n'
    obtain ⟨s,f'⟩ := mem_sdiff.mp p'
    have yH : y ∈ Hh := mem_sdiff.mpr ⟨s,fun a => f' (e.right.closed _ j _ a d)⟩
    apply o
    refine mem_image.mpr ⟨y,mem_anchors.mpr ⟨yH,d⟩,?_⟩
    rw [← eq,z y yH]
    by_cases ne : y = x
    · subst y; simp
    rw [update_of_ne ne,update_of_ne ne,t y (mem_filter.mpr ⟨yH,degIn_pos_iff.mpr ⟨v,j,d.symm⟩⟩)]
  obtain ⟨_,good,_⟩ := finish_piece r rest
  exact crit.bad ⟨_,good.bound,good.valid⟩

theorem leaf_diverges (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (p : Component G Ll P) (d : Component G Ll D)
    (ne : D ≠ P) (i : v ∈ P) (size : degIn G Hh v = 3)
    (all : ∀ x ∈ anchors G Hh v, ∃ U, Passage G S U P x ∧ Responsive G U x ∧ Avoiding G S P U D) :
    False := by
  let T := anchors G Hh v
  have s : T.card = 3 := size
  have two := fun v i => (tri v i).le
  have b : Base G S D := ⟨crit,d.sub,d.nonempty,two⟩
  obtain ⟨c,col⟩ := b.start
  have highcol : FourOn G Hh c := ⟨fun _ j => col.bound _ (b.outside j),
    fun _ j _ k => col.valid _ (b.outside j) _ (b.outside k)⟩
  have trials (x) (j : x ∈ T) : ∃ a < 4, c x ≠ a ∧ ¬ListCol G P (palette G Hh (update c x a)) := by
    obtain ⟨U,e,r,path⟩ := all x j
    exact forced_trial crit two e r path col
  choose! f bound diff bad using trials
  have inj' (x) (j : x ∈ T) : Set.InjOn (update c x (f x)) ↑T :=
    (tight_lists (low_piece p) (bad x j) i).2
  have inj : Set.InjOn c ↑T := by
    intro x j y k eq
    obtain ⟨z,h,g⟩ := not_subset.mp (show ¬T ⊆ {x,y} by
      intro t
      have r := (card_le_card t).trans (card_insert_le ..)
      rw [card_singleton,s] at r
      omega)
    simp only [mem_insert,mem_singleton,not_or] at g
    apply inj' z h j k
    rwa [update_of_ne (Ne.symm g.1),update_of_ne (Ne.symm g.2)]
  have sub : T.image c ⊆ range 4 :=
    image_subset_iff.mpr fun _ j => mem_range.mpr (highcol.bound _ (mem_anchors.mp j).1)
  obtain ⟨a,h⟩ := card_eq_one.mp (show (range 4 \ T.image c).card = 1 by
    rw [card_sdiff_of_subset sub,card_range,card_image_iff.mpr inj,s])
  have forced (x) (j : x ∈ T) : f x = a := by
    apply mem_singleton.mp
    rw [← h]
    refine mem_sdiff.mpr ⟨mem_range.mpr (bound _ j),?_⟩
    intro m
    obtain ⟨y,k,e⟩ := mem_image.mp m
    have n : y ≠ x := by rintro rfl; exact diff _ j e
    exact n (inj' x j k j (by rw [update_of_ne n,update_self,e]))
  have cap (x) (j : x ∈ T) : degIn G P x ≤ 2 := by
    obtain ⟨_,e,_⟩ := all x j
    have := e.budget deg tri
    have := (mem_filter.mp e.port).2
    omega
  obtain ⟨x,j,k⟩ := spare_lists_preserve (a := a) (low_piece p) highcol
    (boundary_sol d p ne col) s.ge inj cap
  exact bad x j (by rwa [forced _ j])

#print axioms leaf_diverges
end ThreeEdges.Boundary
