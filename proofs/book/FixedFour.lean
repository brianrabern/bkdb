import FollowRow
import ExitReduction

/-! # A fixed four can return only with its double contact -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w y z u : V} {D U B T : Finset V} {K : Holds V}
    {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (cur : (P.chosen G r).current K t)
    (f : Witness G (t b) F T)
include m cur f

/-- A missed edge at a fixed vertex cannot lie in a triangle of the part. -/
theorem triangle_closed (zt : z ∈ T) (fix : z ∈ fixed G t b)
    (xs : x ∈ t b) (ys : y ∈ t b) (zx : G.Adj z x) (zy : G.Adj z y)
    (xy : G.Adj x y) : x ∈ T := by
  by_contra no
  obtain ⟨_,_,C,k,xc,only⟩ := pendant_of_missed m cur.1.1.1 f zt fix xs zx no
  have yc := (mem_counted.mp k).2.2 _ xc _ (mem_erase.mpr ⟨zy.ne.symm,ys⟩) xy
  exact xy.ne.symm (only y yc zy)

/-- A release touching a fixed witness vertex must be in the witness. -/
theorem release_closed (zt : z ∈ T) (fix : z ∈ fixed G t b)
    (rx : Release G (t b) x) (zx : G.Adj z x) : x ∈ T := by
  by_contra no
  obtain ⟨_,_,C,k,xc,only⟩ := pendant_of_missed m cur.1.1.1 f zt fix rx.1 zx no
  obtain ⟨y,yc,zy,ne⟩ := double_contact m (cur.1.1.1 b).1 (f.sub zt) rx k xc x
  exact ne (only y yc zy)

theorem four_closed (fix : B ⊆ fixed G t b) (size : B.card = 4) (cl : CliqueOn G B)
    (hit : ¬ Disjoint B T) : B ⊆ T := by
  classical
  obtain ⟨z,zb,zt⟩ := not_disjoint_iff.mp hit
  intro x xb
  by_cases e : z = x
  · exact e ▸ zt
  obtain ⟨y,yb,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z,x} : Finset V).card < B.card from lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert,mem_singleton,not_or] at out
  exact triangle_closed m cur f zt (fix zb) (mem_filter.mp (fix xb)).1 (mem_filter.mp (fix yb)).1
    (cl _ zb _ xb e) (cl _ zb _ yb (Ne.symm out.1)) (cl _ xb _ yb (Ne.symm out.2))

theorem four_unique (fix : B ⊆ fixed G t b) (size : B.card = 4) (cl : CliqueOn G B)
    (sub : B ⊆ T) (zb : z ∈ B)
    (rx : Release G (t b) x) (ry : Release G (t b) y) (zx : G.Adj z x) (zy : G.Adj z y) :
    x = y := by
  classical
  by_contra ne
  have xt := release_closed m cur f (sub zb) (fix zb) rx zx
  have yt := release_closed m cur f (sub zb) (fix zb) ry zy
  have inc : insert x (insert y (B.erase z)) ⊆ anchors G T z := by
    refine insert_subset (mem_anchors.mpr ⟨xt,zx⟩) (insert_subset (mem_anchors.mpr ⟨yt,zy⟩) ?_)
    intro i hi
    obtain ⟨iz,ib⟩ := mem_erase.mp hi
    exact mem_anchors.mpr ⟨sub ib,cl _ zb _ ib iz.symm⟩
  have out {i} (ri : Release G (t b) i) : i ∉ B.erase z :=
    fun k => (mem_filter.mp (fix (mem_of_mem_erase k))).2 ri
  obtain ⟨low,eq⟩ := fixed_low m cur.1.1.1 f (sub zb) (fix zb)
  have n := card_le_card inc
  unfold degIn at low
  rw [card_insert_of_notMem (by simp [ne,out rx]),card_insert_of_notMem (out ry),
    card_erase_of_mem zb,size,← eq,low] at n
  omega

/-- If w is across, every occupant of the enlarged row must see z.
Two such contacts cannot fit at a fixed vertex of a four. -/
theorem Domain.four_stays (sel : P.Selected G r K) (a : P.Domain G r K b D U s)
    (path : ReflTransGen (P.Move G r K b) s t) (many : 1 < (U ∩ s b).card)
    (wu : w ∈ U) (fix : B ⊆ fixed G t b) (size : B.card = 4) (cl : CliqueOn G B)
    (hit : ¬ Disjoint B T) (zb : z ∈ B) (wz : G.Adj w z) : w ∈ T := by
  classical
  have sub := four_closed m cur f fix size cl hit
  rcases (cur.1.1.1 b).2 w with ws | ws
  · exact release_closed m cur f (sub zb) (fix zb) ((a.along m sel path).release _ wu ws) wz.symm
  obtain ⟨R,ur,d,n⟩ := a.follow m sel path
  have touch {i} (h : i ∈ R ∩ t b) : Release G (t b) i ∧ G.Adj z i := by
    obtain ⟨ir,it⟩ := mem_inter.mp h
    have ri := d.release _ ir it
    have ne : z ≠ i := fun e => (mem_filter.mp (fix zb)).2 (e.symm ▸ ri)
    have tr := d.trial m sel ir it (ur wu) ws
    exact ⟨ri,(tr.sees m sel f (sub zb) ne wz).symm⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (many.trans_le n)
  exact (ne (four_unique m cur f fix size cl sub zb
    (touch hx).1 (touch hy).1 (touch hx).2 (touch hy).2)).elim

#print axioms Domain.four_stays
end ThreeEdges.Support.Policy
