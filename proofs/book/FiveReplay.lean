import FourContact

/-! # A nontrivial four-cut or a five-exit witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (walk : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
    (hit : (W.erase x ∩ T).Nonempty) (touch : (W.erase x ∩ Y).Nonempty)
variable (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (diff : w ≠ q)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)

include m sel sink d next path cur f other after walk now j o rival diff steps touch hit in
theorem Offer.capped_charge {M : Finset V} (row : M ⊆ anchors G (W.erase x) w)
    (thin : ThinReturn G t b F T w) (no : ¬ ProperFour I Y)
    (few : exits G t b T T ≤ 4 ∨ exits G s b W W ≤ 5)
    (wt : w ∈ T) (qy : q ∈ Y) (colour : ColOn G ((T \ W.erase x).erase w) 4) :
    let A := W.erase x
    let S := A ∩ T
    let R := A ∩ Y
    crossing J S (A \ S) + (M \ S).card + 2 ≤
      4 + min 2 (exits G s b W (R \ S)) := by
  intro A S R
  have both := o.replay_charge m sel sink d next path cur f other after walk now j touch rival
    diff steps row no wt qy colour
  dsimp only at both
  have zero := d.row_bound m sel sink next path cur f row wt
  dsimp only at zero
  have spent := o.three_spent m sel sink d next path cur f hit thin.1 wt
    (show W.erase x ∩ Y ⊆ W.erase x from inter_subset_left)
  have lim := thin.2.1
  unfold R S A
  omega

variable {R D Q : Finset V} (rd : P.Ready G r K s b R D Q)
    (hx : x ∈ R) (size : 3 ≤ R.card) (hw : w ∈ Q) (hq : q ∈ Q)

include m sel sink d next path cur f other after walk now j hit touch o rival diff steps rd hx size hw hq
/-- If all three witnesses have at most five exits and the returns
are thin, the start has a proper four-cut. When both returns have
at most four exits, no bound at the start is needed. -/
theorem Ready.five_replay (thin : ThinReturn G t b F T w) (light : ThinReturn G p b I Y q)
    (few : exits G s b W W ≤ 5 ∨ (exits G t b T T ≤ 4 ∧ exits G p b Y Y ≤ 4)) :
    ProperFour J W := by
  classical
  by_contra no
  obtain ⟨ls,wt,col,outer⟩ := o.thin_contact m sel sink d next path cur f hit no thin
  obtain ⟨lr,qy,col',_⟩ := rival.thin_contact m sel sink other after walk now j touch no light
  have row (a) (ha : a ∈ Q) : R.erase x ⊆ anchors G (W.erase x) a := by
    intro i k
    obtain ⟨ne,ir⟩ := mem_erase.mp k
    have mem := mem_union_left Q ir
    have xi := rd.domain.adjacent sel (mem_union_left Q hx) mem ne.symm
    have ai := rd.domain.adjacent sel (mem_union_right R ha) mem
      (fun eq => Finset.disjoint_left.mp (d.cur.1.1.1 b).1.disj (rd.here ir) (eq ▸ rd.away ha))
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨ne,(d.all_contacts m (rd.here ir) xi).1⟩,ai⟩
  have one := o.capped_charge m sel sink d next path cur f other after walk now j hit touch rival diff
    steps (row _ hw) thin light.1 (by omega) wt qy col
  have restored := o.restore_of_outer m sel sink d next path cur f other after diff steps
    outer col
  have back := rival.replay m sel sink other after d next diff.symm walk
  have last := (o.ready.domain.along m sel (d.return_path next back)).cur
  have two := rival.capped_charge m sel sink other after walk now j d next back last restored touch hit o
    diff.symm .refl (row _ hq) light thin.1 (by omega) qy wt col'
  have eq := insert_erase d.mem
  have cap := (degIn_mono (erase_subset x W) x).trans (capJ m d.cur d.witness _ d.mem)
  have bound {U : Finset V} (h : U ⊆ W.erase x) : exits G s b W U ≤ U.card :=
    exits_le_vertices m d.cur d.witness (h.trans (erase_subset ..))
  have big := five_on_replay (show CriticalOn J (insert x (W.erase x)) by rw [eq]; exact d.witness.critical)
    (by rwa [eq]) (notMem_erase _ _) cap inter_subset_left inter_subset_left hit touch ls lr
    (show 2 ≤ (R.erase x).card by rw [card_erase_of_mem hx]; omega)
    (rd.common_three m sel sink d next path cur f other after walk now j hx size hw hq)
    (bound (sdiff_subset.trans inter_subset_left)) (bound (sdiff_subset.trans inter_subset_left))
    one two
  omega

#print axioms Ready.five_replay
end ThreeEdges.Support.Policy
