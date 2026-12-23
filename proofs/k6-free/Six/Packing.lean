import Six.ThreeCycles

/-! # Odd cycles from a final critical subset and both neighbouring twins -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C S T W Z : Finset V} {x y z p i j q : V}

omit [Fintype V] in
/-- A high has four independent neighbours. Even one of them needs
at least three neighbours outside that set. -/
theorem further_highs (c : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (f : G.CliqueFree 3) (den : DensityFour G) (h : High G S x) :
    ∃ y z, High G S y ∧ High G S z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj y z := by
  obtain ⟨v,vs,e⟩ := degIn_pos_iff.mp (show 0 < degIn G S x by rw [h.2]; decide)
  have dis : Disjoint (anchors G S x) (anchors G S v) :=
    disjoint_left.mpr fun _ a b => no_common f (mem_anchors.mp a).2 e.symm (mem_anchors.mp b).2
  have size := card_le_card (union_subset (filter_subset (G.Adj x) S) (filter_subset (G.Adj v) S))
  change (anchors G S x ∪ anchors G S v).card ≤ S.card at size
  rw [card_union_of_disjoint dis] at size
  change degIn G S x + degIn G S v ≤ S.card at size
  have many : 3 ≤ ((highs G S).erase x).card := by
    rw [card_erase_of_mem (mem_highs.mpr h)]
    have := c.le_degIn vs
    have := h.2
    have := den f S c
    have := (cut_degrees c four).2.2
    omega
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (show 1 < ((highs G S).erase x).card by omega)
  obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < ((highs G S).erase x).card by rw [card_pair n]; omega)
  have usePair : ∀ u ∈ (highs G S).erase x, ∀ v ∈ (highs G S).erase x,
      u ≠ v → ¬ G.Adj u v →
      ∃ y z, High G S y ∧ High G S z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj y z :=
    fun u hu v hv uv miss => ⟨u,v,mem_highs.mp (mem_erase.mp hu).2,
      mem_highs.mp (mem_erase.mp hv).2,(mem_erase.mp hu).1,(mem_erase.mp hv).1,uv,miss⟩
  by_cases ab : G.Adj a b
  · by_cases aw : G.Adj a w
    · exact usePair b hb w hw (fun l => out (by simp [l])) (no_common f aw ab.symm)
    exact usePair a ha w hw (fun l => out (by simp [l])) aw
  exact usePair a ha b hb n ab

/-- Four disjoint, mutually anticomplete cycles outside C. Two
see p and the other two miss all of C except possibly p. -/
def PackedAt (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : V) : Prop :=
  ∃ A B Y Z : Finset V, SixCycle G A ∧ SixCycle G B ∧ SixCycle G Y ∧ SixCycle G Z ∧
    Apart G A B ∧ Apart G A Y ∧ Apart G A Z ∧ Apart G B Y ∧ Apart G B Z ∧ Apart G Y Z ∧
    Disjoint C A ∧ Disjoint C B ∧ Touch G A p ∧ Touch G B p ∧
    Disjoint C Y ∧ Disjoint C Z ∧ Apart G (C.erase p) Y ∧ Apart G (C.erase p) Z

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

namespace Trace
variable {r : Trace G J R C p} (b : Trace G J R C i) (a : Trace G J R C j)

/-- The path of a promoted twin cannot even be touched by a high
of the original optimum. -/
theorem avoids_path (m : Promotion G r.A r.B r.t (C.erase p) q y W)
    (h : High G r.A z) : ¬ Touch G W z := by
  rintro ⟨v,hv,e⟩
  obtain ⟨U,l⟩ := activity d f r.active.opt h
  exact disjoint_left.mp (m.unused d f l) (l.sees ((m.back d f).sub hv) e) hv

include b in
/-- Every high of D except its root supplies an odd cycle anticomplete
to the cycle closed by the adjacent twin. -/
theorem mate_apart (o : OddCycleOn G C) (e : G.Adj p i)
    (m : Promotion G r.A r.B r.t (C.erase p) q b.t W)
    (h : High G r.D y) (ne : y ≠ r.t) (k : Active G r.A r.B y T) :
    Apart G (insert b.t W) (insert y T) := by
  have gone := r.gone d f ((b.twin.2.2 p r.root).mpr e) (b.ends o)
  have by' : b.t ≠ y := fun l => gone (l.symm ▸ h.1)
  have ba := (m.profile d f).1
  have s := r.active.opt.1.1
  have bt : b.t ∉ T := fun l => disjoint_left.mp s ba (k.piece.sub l)
  have yw : y ∉ W := fun l => disjoint_left.mp s k.high.1 ((m.back d f).sub l)
  have tw := m.unused d f k
  constructor
  · rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun l => bt ((mem_insert.mp l).resolve_left by'),yw,tw.symm⟩
  intro u hu v hv g
  rcases mem_insert.mp hu with rfl|uw <;> rcases mem_insert.mp hv with rfl|vt
  · exact gone (critical_neighbour d r.active.opt r.sub h ba g.symm)
  · have away := k.private_path d f r.active ne
    have vq : v ≠ q := fun l => disjoint_left.mp away vt (l ▸ m.pos)
    have w := m.dst.sees (mem_erase.mpr ⟨vq,mem_insert_of_mem (k.piece.sub vt)⟩) g
    exact disjoint_left.mp tw vt w
  · exact disjoint_left.mp tw (k.sees ((m.back d f).sub uw) g.symm) uw
  exact disjoint_left.mp tw vt ((m.back d f).closed _ uw _ (k.piece.sub vt) g)

theorem mate_off_cycle (h : High G r.D y) (ne : y ≠ r.t) (k : Active G r.A r.B y T) :
    Disjoint C (insert y T) ∧ Apart G (C.erase p) (insert y T) := by
  obtain ⟨pa,small⟩ := r.old_low d f
  have yp : y ≠ p := by
    intro eq
    have := (r.crit.le_degIn h.1).trans (degIn_mono (G := G) r.sub y)
    rw [eq] at this
    omega
  have dis := r.active.private_path d f k ne.symm
  have out : Disjoint C (insert y T) := by
    refine disjoint_left.mpr fun v vc hv => ?_
    rcases mem_insert.mp hv with rfl|vt
    · exact k.out (r.active.piece.sub (mem_erase.mpr ⟨yp,vc⟩))
    have vp : v ≠ p := fun l => disjoint_left.mp k.opt.1.1 pa (l ▸ k.piece.sub vt)
    exact disjoint_left.mp dis (mem_erase.mpr ⟨vp,vc⟩) vt
  refine ⟨out,out.mono_left (erase_subset ..),?_⟩
  intro i hi v hv e
  rcases mem_insert.mp hv with rfl|vt
  · exact r.active.across hi f d k.high ne.symm e.symm
  exact disjoint_left.mp dis (r.active.piece.closed _ hi _ (k.piece.sub vt) e) vt

include b a in
theorem Final.packing (last : r.Final) (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j) (den : DensityFour G) :
    PackedAt G C p := by
  obtain ⟨_,W,m,wl,eq,_⟩ := last.promote d f b o e
  obtain ⟨_,Z,l,zl,eq',_⟩ := last.promote d f a o g
  have left := twin_path d f b e m wl eq
  have right := twin_path d f a g l zl eq'
  have arms := left.apart f r.before.1.1.1 right (b.distinct a c n)
    (paths_disjoint d f b a o c g n m l)
  have four := fun v (h : v ∈ r.D) =>
    (degIn_mono (G := G) r.sub v).trans (max_four d r.active.opt (r.sub h))
  obtain ⟨y,z,hy,hz,ny,nz,yz,miss⟩ := further_highs r.crit four f den r.high
  obtain ⟨P,k⟩ := activity d f r.active.opt (lift_high d r.active.opt r.sub hy).1
  obtain ⟨Q,t⟩ := activity d f r.active.opt (lift_high d r.active.opt r.sub hz).1
  have off : ∀ {u D}, RootedPath G r.I r.L (C.erase p) p u D → u ∉ C →
      Disjoint C (insert u D) := by
    intro u D path out
    refine disjoint_left.mpr fun v vc hv => ?_
    have vd := (mem_insert.mp hv).resolve_left (fun h => out (h ▸ vc))
    have vp : v ≠ p := fun h => disjoint_left.mp r.before.1.1.1
      (r.before.2.1 (low_mem.mp r.before.2.2.2.1).1) (h ▸ path.piece.sub vd)
    exact disjoint_left.mp path.away (mem_erase.mpr ⟨vp,vc⟩) vd
  obtain ⟨yc,ya⟩ := mate_off_cycle d f hy ny k
  obtain ⟨zc,za⟩ := mate_off_cycle d f hz nz t
  exact ⟨_,_,insert y P,insert z Q,left.cycle,right.cycle,
    ⟨k.ring.odd,k.ring.large,k.ring.sat⟩,⟨t.ring.odd,t.ring.large,t.ring.sat⟩,
    arms,mate_apart d f b o e m hy ny k,mate_apart d f b o e m hz nz t,
    mate_apart d f a o g l hy ny k,mate_apart d f a o g l hz nz t,
    apart d r.active.opt k.high t.high yz miss k.ring t.ring,
    off left b.twin.1,off right a.twin.1,⟨_,mem_insert_self ..,left.edge⟩,
    ⟨_,mem_insert_self ..,right.edge⟩,yc,zc,ya,za⟩

end Trace

theorem Family.packed (k : Family G J R C x) (den : DensityFour G)
    (pc : p ∈ C) (px : p ≠ x) (miss : ¬ G.Adj x p) : PackedAt G C p := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (anchors G C p).card from
    (show 1 < degIn G C p by rw [k.odd.2.2.2 p pc]; decide))
  obtain ⟨ic,e⟩ := mem_anchors.mp hi
  obtain ⟨jc,g⟩ := mem_anchors.mp hj
  obtain ⟨r,_,_,_,_,_,last⟩ := (k.data p pc px).recut d f
  change r.Final at last
  exact last.packing d f (k.data i ic (fun l => miss (l ▸ e.symm)))
    (k.data j jc (fun l => miss (l ▸ g.symm))) k.odd k.crit e g ne den

/-- The two packings are relative to the same fifth cycle. The
four cycles chosen on one side need not avoid those on the other. -/
def AdjacentPackings (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C, SixCycle G C ∧ ∃ p ∈ C, ∃ i ∈ C, G.Adj p i ∧ Centre G p ∧ Centre G i ∧
    PackedAt G C p ∧ PackedAt G C i

theorem five_of_no_adjacent_packings (den : DensityFour G) (no : ¬ AdjacentPackings G) :
    G.Colorable 5 := by
  by_contra bad
  obtain ⟨_,_,C,_,⟨k⟩⟩ := trace_family d f den bad
  obtain ⟨p,pc,i,ic,e,m,l,h,n,s,t⟩ := k.adjacent_centres d f
  exact no ⟨C,⟨k.odd,k.size,k.sat⟩,p,pc,i,ic,e,⟨k.sat _ pc,k.internal _ pc h m,s⟩,
    ⟨k.sat _ ic,k.internal _ ic n l,t⟩,k.packed d f den pc h m,k.packed d f den ic n l⟩

end BK9.Six
