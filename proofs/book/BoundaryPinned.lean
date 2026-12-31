import BoundaryFeeders
import LowEdgeArrows

/-! # What can remain unsolved after fixing some of the high colours? -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

/-- A minimal unsatisfiable family is closed backwards along every free link.
Every member can be made the unique failure within the family. -/
theorem pinned (crit : CriticalOn G S) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (start : FourOn G Hh f) (T : Finset V) :
    ∃ B : Finset (Finset V), B.Nonempty ∧
      (∀ D ∈ B, Component G Ll D ∧ ∃ c, FourOn G Hh c ∧ (∀ v ∈ T, c v = f v) ∧
        ¬ListCol G D (palette G Hh c)) ∧
      ∀ D ∈ B, ∀ P x, Passage G S P D x → Responsive G D x → x ∉ T → P ∈ B := by
  let works (B : Finset (Finset V)) := ∃ c, FourOn G Hh c ∧ (∀ v ∈ T, c v = f v) ∧
    ∀ D ∈ B, ListCol G D (palette G Hh c)
  let all := (Ll).powerset.filter (Component G Ll)
  have bad : ¬works all := by
    rintro ⟨c,col,_,ok⟩
    have g : ListCol G Ll (palette G Hh c) :=
      list_components fun D h => ok D (mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩)
    obtain ⟨d,l,r⟩ := glue (D := S) (E := Ll) (L := fun _ => range 4)
      (fun _ i => mem_range.mpr (col.bound _ i)) col.valid g
    exact crit.bad ⟨d,fun _ i => mem_range.mp (l _ i),r⟩
  obtain ⟨B,b,h⟩ := exists_min_image (all.powerset.filter (fun W => ¬works W)) card
    ⟨all,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨sub,no⟩ := mem_filter.mp b
  have member (D) (i : D ∈ B) := (mem_filter.mp (mem_powerset.mp sub i)).2
  have trial (D) (i : D ∈ B) : works (B.erase D) := by
    by_contra n
    exact (card_erase_lt_of_mem i).not_ge (h _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),n⟩))
  have fails (D) (c) (col : FourOn G Hh c) (same : ∀ v ∈ T, c v = f v)
      (rest : ∀ U ∈ B.erase D, ListCol G U (palette G Hh c)) :
      ¬ListCol G D (palette G Hh c) := by
    intro ok
    apply no
    refine ⟨c,col,same,fun U i => ?_⟩
    by_cases n : U = D
    · exact n.symm ▸ ok
    exact rest _ (mem_erase.mpr ⟨n,i⟩)
  refine ⟨B,?_,fun D i => ?_,?_⟩
  · by_contra! e
    exact no ⟨_,start,fun _ _ => rfl,by simp [e]⟩
  · obtain ⟨c,col,k,r⟩ := trial D i
    exact ⟨member D i,c,col,k,fails D c col k r⟩
  intro D i P x e resp free
  by_contra out
  obtain ⟨c,col,k,r⟩ := trial D i
  have xh := (mem_filter.mp e.port).1
  obtain ⟨a,n,q⟩ := spare col x (two _ xh)
  have law (d : V → ℕ) (p : FourOn G Hh d) (g : ∀ v ∈ T, d v = f v)
      (s : ∀ U ∈ B.erase D, ListCol G U (palette G Hh d)) : Level G Hh D d :=
    level_of_failure e.right.sub e.right.nonempty (show Hh ⊆ S from sdiff_subset)
      (disjoint_left.mpr fun _ j l => (mem_sdiff.mp j).2 (e.right.sub l)) p (fails D d p g s)
  apply (law c col k r).breaks resp col xh n
  apply law _ q
  · intro v j
    rw [update_of_ne (show v ≠ x by rintro rfl; exact free j),k _ j]
  intro U j
  obtain ⟨ne,l⟩ := mem_erase.mp j
  have u := member _ l
  obtain ⟨g,y,z⟩ := r _ j
  refine ⟨g,fun v m => ?_,z⟩
  have eq : (anchors G Hh v).image (update c x a) = (anchors G Hh v).image c := by
    apply image_congr
    intro w t
    apply update_of_ne
    rintro rfl
    rcases e.cover _ (u.sub m) (mem_anchors.mp t).2.symm with p|p
    · exact out ((u.unique e.left m p) ▸ l)
    exact ne (u.unique e.right m p)
  unfold palette
  rw [eq]
  exact y v m

/-- Any matching of nonedges of the high graph may be made monochromatic
pair by pair. -/
theorem paint [Finite V] (m : Core G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    {ι : Type} (u v : ι → V) (iu : Injective u) (iv : Injective v)
    (sep : ∀ i j, u i ≠ v j) (apart : ∀ i, ¬G.Adj (u i) (v i)) :
    ∃ f, FourOn G Hh f ∧ ∀ i, f (u i) = f (v i) := by
  let := Fintype.ofFinite V
  obtain ⟨p,size,ind,k,_⟩ := Arrows.matching u v iu iv sep apart Hh
  obtain ⟨g,l,r⟩ := Arrows.agreements two
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) size
  refine ⟨g ∘ p,⟨fun _ i => l _ (mem_image_of_mem _ i),fun x i y j adj =>
    r _ (mem_image_of_mem _ i) _ (mem_image_of_mem _ j)
      (.inl ⟨ind _ i _ j adj,x,mem_filter.mpr ⟨i,rfl⟩,y,mem_filter.mpr ⟨j,rfl⟩,adj⟩)⟩,
    fun i => congrArg g (k i)⟩

end ReturnTree
end ThreeEdges.Boundary
