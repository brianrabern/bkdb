import Routes
import FreeEight

/-! # Balance before fixing any vertices -/

namespace ThreeEdges.Support

open Finset SimpleGraph BK9 BK9.V3.Partition

variable {V I L : Type} [DecidableEq V] [DecidableEq I] [DecidableEq L]
    {A : Rows V I L} {s : Sides V} {b : Bool} {x w : V}

namespace Rows

omit [DecidableEq L] in
private theorem replace (X : Finset V) (hx : x ∈ X) (hw : w ∉ X) (i : L)
    (eq : A.index x ∈ A.codes i ↔ A.index w ∈ A.codes i) :
    (A.pool i (insert w (X.erase x))).card = (A.pool i X).card := by
  unfold pool
  rw [filter_insert,filter_erase]
  by_cases e : A.index x ∈ A.codes i
  · rw [ite_eq_left (eq.mp e),card_insert_of_notMem,card_erase_of_mem (mem_filter.mpr ⟨hx,e⟩)]
    · have positive := card_pos.mpr (show (A.pool i X).Nonempty from ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
      unfold pool at positive
      omega
    · exact fun m => hw (mem_filter.mp (mem_of_mem_erase m)).1
  rw [ite_eq_right (mt eq.mpr e),erase_eq_of_notMem (show x ∉ (X.filter fun v => A.index v ∈ A.codes i) from fun m => e (mem_filter.mp m).2)]

omit [DecidableEq I] [DecidableEq V] [DecidableEq L] in
theorem same {i : L} (hx : A.index x ∈ A.codes i) (hw : A.index w ∈ A.codes i) (j : L) :
    A.index x ∈ A.codes j ↔ A.index w ∈ A.codes j :=
  ⟨fun h => A.separate hx h ▸ hw,fun h => A.separate hw h ▸ hx⟩

variable [Fintype V] [Fintype L]

omit [DecidableEq L] [Fintype V] [Fintype L] in
theorem outside_swap (dis : Disjoint (s b) (s (!b))) (hx : x ∈ s b) (hw : w ∈ s (!b))
    (same : ∀ j, A.index x ∈ A.codes j ↔ A.index w ∈ A.codes j)
    (i : L) : (A.outside (exchange s b x w) i).card = (A.outside s i).card := by
  unfold outside exchange
  by_cases e : A.side i = b
  · rw [ite_eq_left e,e]
    exact replace _ hx (disjoint_right.mp dis hw) i (same i)
  rw [ite_eq_right e]
  have other : A.side i = !b := Bool.eq_not_of_ne e
  rw [other]
  exact replace _ hw (disjoint_left.mp dis hx) i (same i).symm

omit [DecidableEq L] in
theorem score_swap (dis : Disjoint (s b) (s (!b))) (hx : x ∈ s b) (hw : w ∈ s (!b))
    (same : ∀ j, A.index x ∈ A.codes j ↔ A.index w ∈ A.codes j) :
    A.score (exchange s b x w) = A.score s := by
  apply sum_congr rfl
  intro i _
  simp only [debt,outside_swap dis hx hw same i]

end Rows

/-- Restrictions such as anchors are fixed before minimization. -/
structure Frame (V I L : Type) where
  rows : Rows V I L
  keep : Sides V → Prop
  free : Sides V → Bool → V → Prop

namespace Frame
variable [Fintype V] [Fintype L] (F : Frame V I L) (G : SimpleGraph V) [DecidableRel G.Adj]

def base (s : Sides V) := Complete G s ∧ F.keep s

def system : System V I where
  index := F.rows.index
  free := F.free
  allowed s := F.base G s ∧ ∀ t, F.base G t → F.rows.score s ≤ F.rows.score t

/-- To test a prospective partner we need just adjacency, the five-clique
exclusion on insertion and the pre-existing restrictions. -/
def test (s : Sides V) (b : Bool) (x : V) (R : Finset V) :=
  R ⊆ anchors G (s (!b)) x ∧ ∀ w ∈ R,
    Free G (insert w ((s b).erase x)) ∧ F.keep (exchange s b x w)

def members (x : V) (X : Finset V) := X.filter fun v => F.rows.index v = F.rows.index x

/-- Free releases use vacancy motion or a direct count in a large
carrier. Only a nonfree release may use an already divided index (a
triple with one member here, or equal halves at a paired index). -/
def alternatives (s : Sides V) (b : Bool) (x : V) :=
  (∃ i, F.rows.side i = b ∧ x ∈ F.rows.outside s i ∧
    F.test G s b x (F.rows.inside s i) ∧
    (((F.rows.carrier i).card + (F.rows.codes i).card ≤ 8 ∧ F.rows.Routes G F.keep s i x) ∨
      ((F.rows.codes i).card = 1 ∧ (F.rows.Eight G s i ∨
        (7 ≤ (F.rows.carrier i).card ∧
         (F.rows.outside s i).card ≤ (F.rows.carrier i).card - 4 ∧
         (F.rows.carrier i).card - 4 ≤ (F.rows.inside s i).card))))) ∨
  (¬ F.free s b x ∧ F.test G s b x (F.members x (s (!b))) ∧
    (((F.members x (s b)).card = 1 ∧ (F.members x (s (!b))).card = 2) ∨
      (F.members x (s b)).card = (F.members x (s (!b))).card))

structure Geometry : Prop where
  seed : ∃ s, F.base G s
  at_release : ∀ s, F.base G s → ∀ b x y, Bare G x y → Release G (s b) x →
    (F.free s b x ∨ Release G (s b) y) → F.alternatives G s b x

variable {F G} (degree : ∀ v, G.degree v ≤ 9)

include degree in
omit [DecidableEq L] in
private theorem stable {R : Finset V} (cur : (F.system G).allowed s)
    (rel : Release G (s b) x) (test : F.test G s b x R) (m : w ∈ R)
    (same : ∀ j, F.rows.index x ∈ F.rows.codes j ↔ F.rows.index w ∈ F.rows.codes j) :
    (F.system G).allowed (exchange s b x w) := by
  have hw := test.1 m
  refine ⟨⟨(cur.1.1.swap_iff degree rel hw).mpr (test.2 w m).1,(test.2 w m).2⟩,?_⟩
  rw [Rows.score_swap (cur.1.1.full b).1 rel.1 (mem_anchors.mp hw).1 same]
  exact cur.2

theorem local_of_geometry (m : Reverse.Minimum G) (h : F.Geometry G) : (F.system G).Local G := by
  classical
  have degree := m.degree_le
  constructor
  · obtain ⟨s,m⟩ := h.seed
    obtain ⟨t,u,best⟩ := exists_min_image (univ.filter (F.base G)) (fun q => F.rows.score q)
      ⟨s,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    exact ⟨t,(mem_filter.mp u).2,fun v mv => best v (mem_filter.mpr ⟨mem_univ _,mv⟩)⟩
  · exact fun _ cur => cur.1.1
  intro s cur b x y bare rx how
  rcases h.at_release s cur.1 b x y bare rx how with
    ⟨i,rfl,hx,test,shape⟩ | ⟨_,test,shape⟩
  · have xi := (mem_filter.mp hx).2
    refine ⟨_,_,test.1,⟨xi,fun _ m => (mem_filter.mp m).2,?_⟩,?_⟩
    · change (F.rows.outside s i).card + (F.rows.codes i).card ≤ (F.rows.inside s i).card + 1
      rcases shape with ⟨size,c⟩ | ⟨one,eight | ⟨_,few,many⟩⟩
      · have supply := Rows.supply cur.1.1.full cur.2 hx (Rows.component_of_routes m c)
        clear * - supply size
        omega
      · obtain ⟨few,many⟩ := eight.supply (cur.1.1.full _).1
        clear * - few many one
        omega
      · rw [one]
        exact Nat.add_le_add_right (few.trans many) 1
    · exact fun w m => stable degree cur rx test m (Rows.same xi (mem_filter.mp m).2)
  · have eq : ∀ w ∈ F.members x (s (!b)), F.rows.index w = F.rows.index x :=
      fun _ hw => (mem_filter.mp hw).2
    refine ⟨_,{F.rows.index x},test.1,⟨mem_singleton_self _,fun w hw => mem_singleton.mpr (eq w hw),?_⟩,?_⟩
    · have many : (F.members x (s b)).card ≤ (F.members x (s (!b))).card := by
        rcases shape with ⟨u,v⟩ | e
        · rw [u,v]
          decide
        exact e.le
      simp only [system,mem_singleton,card_singleton]
      exact Nat.add_le_add_right many 1
    · exact fun w hw => stable degree cur rx test hw (fun j => by rw [eq w hw])

theorem separate (m : Reverse.Minimum G) (h : F.Geometry G) : ∃ K, (F.system G).Separated G K :=
  System.separate (local_of_geometry m h) m.degree_le

#print axioms local_of_geometry
#print axioms separate
end Frame
end ThreeEdges.Support
