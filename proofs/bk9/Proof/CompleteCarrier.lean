import ExtraCandidates

/-! # A fixed low completing a node with paired highs, XV §4 -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj] {F : Restriction A N V} {D : Displays G F}
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {s : A} {x y u v a b c i j k : V} {n : N}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
include q

theorem places (hx : OffHigh J S P x) (xn : x ∈ F.family.pool n) :
    ((F.site n).carrier ∩ F.H s).card ≤ if (F.site n).seven then 3 else 2 := by
  have order := (F.site n).order
  have eq := card_sdiff_add_card_inter (F.site n).carrier (F.H s)
  cases seven : (F.site n).seven with
  | false =>
    have := q.four hx xn seven
    rw [seven] at order
    simp at order ⊢
    omega
  | true =>
    obtain ⟨_,high⟩ := q.moving hx
    have := D.current_four s n x ⟨high.1,xn⟩ seven
    rw [seven] at order
    simp at order ⊢
    omega

theorem paired_node (hx : OffHigh J S P x) (hy : OffHigh J S P y)
    (ne : x ≠ y) (xn : x ∈ F.family.pool n) (yn : y ∈ F.family.pool n)
    (uh : u ∈ F.H s) (un : u ∈ (F.site n).carrier) (fixed : u ∉ F.family.pool n) :
    (F.site n).seven = true ∧ F.family.occupancy n = 2 := by
  have lo : 2 ≤ F.family.occupancy n := by
    rw [← F.family.size s n,← card_pair ne]
    exact card_le_card (insert_subset (mem_inter.mpr ⟨xn,q.inside hx.1.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨yn,q.inside hy.1.1⟩)))
  have sub : insert u (F.family.occupied s n) ⊆ (F.site n).carrier ∩ F.H s :=
    insert_subset (mem_inter.mpr ⟨un,uh⟩)
      (fun _ hv => mem_inter.mpr ⟨in_carrier (F.family.within s n hv),(mem_inter.mp hv).2⟩)
  have le := (card_le_card sub).trans (q.places hx xn)
  rw [card_insert_of_notMem (fun h => fixed (F.family.within s n h)),F.family.size] at le
  split at le
  · exact ⟨by assumption,by omega⟩
  · omega

include p

theorem fixed_three (hu : u ∈ lowPart K 4 R) (su : SeesThree K R u a b c)
    (out : u ∉ protectedSet J S P) : u ∉ F.family.pool n := by
  intro un
  have ur := (mem_filter.mp hu).1
  have different {x} (hx : HighAt K R x) : u ≠ x := by
    rintro rfl
    have := hx.2
    have := (mem_filter.mp hu).2
    omega
  let B := (F.site n).carrier ∩ F.H s
  have mem {x} (hx : HighAt K R x) (ux : K.Adj u x) : x ∈ F.family.pool n ∧ x ∈ B := by
    obtain ⟨k,_,xk⟩ := q.moving (p.off hx)
    have eq := q.same (p.off hx) (p.sub ur) ((p.restore_tip ur out hx).mp ux).symm xk un
    subst k
    exact ⟨xk,mem_inter.mpr ⟨in_carrier xk,q.inside (p.sub hx.1)⟩⟩
  obtain ⟨an,ha⟩ := mem su.ha.1 su.ua
  have us : u ∈ B := mem_inter.mpr ⟨in_carrier un,q.inside (p.sub ur)⟩
  have sub : ({u,a,b,c} : Finset V) ⊆ B := insert_subset us (insert_subset ha
    (insert_subset (mem su.hb.1 su.ub).2 (singleton_subset_iff.mpr (mem su.hc.1 su.uc).2)))
  have le := (card_le_card sub).trans (q.places (p.off su.ha.1) an)
  rw [card_eq_four.mpr ⟨u,a,b,c,different su.ha.1,different su.hb.1,different su.hc.1,
    su.ab,su.ac,su.bc,rfl⟩] at le
  split at le <;> omega

variable [Fintype N] [Fintype V] [DecidableEq N]

theorem completion (hu : u ∈ lowPart K 4 R) (hv : v ∈ lowPart K 4 R) (uv : K.Adj u v)
    (su : SeesThree K R u a b c) (sv : SeesThree K R v i j k) :
    ∃ x ∈ ({a,b,c} : Finset V), ∃ y ∈ ({a,b,c} : Finset V),
      K.Adj x y ∧ ¬ D.exceptional x ∧ ¬ D.exceptional y := by
  have out := q.unmarked_three p hu hv uv su sv
  obtain ⟨x,xm,n,xn,un⟩ := q.hit p hu su out
  obtain ⟨⟨hx,y,hy,xy⟩,_⟩ := su.of_mem xm
  obtain ⟨l,_,yl⟩ := q.moving (p.off hy)
  have eq := q.same (p.off hx) (p.sub hy.1) ((p.restore_high hx hy).mp xy) xn yl
  subst l
  have ur := (mem_filter.mp hu).1
  have uh := q.inside (p.sub ur)
  have yv : y ≠ v := by
    rintro rfl
    have := hy.2
    have := (mem_filter.mp hv).2
    omega
  have yu : y ≠ u := by
    rintro rfl
    have := hy.2
    have := (mem_filter.mp hu).2
    omega
  have uy := (p.restore_tip ur out hy).mpr (q.touch (p.off hy) yl un uh yu).2.symm
  have ym := (su.only hu hv uv hy.1 uy).resolve_left yv
  obtain ⟨seven,two⟩ := q.paired_node (p.off hx) (p.off hy) xy.ne xn yl uh un
    (q.fixed_three p hu su out)
  exact ⟨x,xm,y,ym,xy,D.seven_pair seven two xn yl⟩

end BK9.V3.Slots.Displays.WitnessPlacement
