import ReadFour

/-! # The eight places of two opposite fours

A five can be omitted from the list when it fits in eight vertices
with a recorded carrier on the other side. Its two opposite fours
already account for all eight places.
-/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Policy V}
    {r s t : Sides V} {b : Bool} {x y w : V} {D Q : Finset V}

/-- Concrete policy read off a single full partition. -/
def required (G : SimpleGraph V) (s : Sides V) : Policy V := fun b D =>
  ¬ (D.card = 5 ∧ ∃ R, Face G (s (!b)) R ∧ G.IsNClique 6 (carrier G R) ∧
    (D ∪ carrier G R).card ≤ 8)

def Backed (P : Policy V) (G : SimpleGraph V) (s : Sides V) :=
  ∀ b D, ¬ P b D → ∃ E, P.has G s (!b) E ∧ (D ∪ E).card ≤ 8

theorem choose (seed : Complete G s) :
    ∃ r, (required G s).Best G r ∧ (required G s).Backed G r := by
  obtain ⟨r,br,keep⟩ := (required G s).best_exists seed
  refine ⟨r,br,?_⟩
  intro b D no
  have n : ¬ required G s b D := no
  obtain ⟨_,Q,f,six,small⟩ := not_not.mp n
  have req : required G s (!b) (carrier G Q) := fun h =>
    (show (6:ℕ) ≠ 5 by decide) (six.card_eq.symm.trans h.1)
  exact ⟨_,keep _ _ six.isClique ⟨req,Q,f,rfl⟩,small⟩

theorem Backed.transfer (a : P.Backed G r) (br : P.Best G r) (cs : P.With G r s) :
    P.Backed G s := by
  intro b D no
  obtain ⟨E,h,small⟩ := a b D no
  exact ⟨E,With.transfer ⟨br.1,rfl⟩ cs h,small⟩

theorem Backed.cover (a : P.Backed G s) (h : Complete G s)
    (sub : Q ⊆ s b) (q : G.IsNClique 4 Q) (le : Q ⊆ D) (no : ¬ P b D) :
    ∃ E, P.has G s (!b) E ∧ D ∪ E = Q ∪ (E ∩ s (!b)) := by
  obtain ⟨E,hasE,cap⟩ := a b D no
  have four := (hasE.occupants (h _).1.left).1.four
  have dis : Disjoint Q (E ∩ s (!b)) := (h b).1.disj.mono sub inter_subset_right
  refine ⟨E,hasE,(eq_of_subset_of_card_le (union_subset_union le inter_subset_left) ?_).symm⟩
  rw [card_union_of_disjoint dis,q.card_eq,four.card_eq]
  exact cap

/-- The other side cannot omit a four completed by a clear vertex.
This also applies to a new carrier containing the same five. -/
theorem Backed.forced (a : P.Backed G s) (h : Complete G s)
    (off : P.clear G s b x) (xs : x ∈ s b) (sub : Q ⊆ s (!b))
    (q : G.IsNClique 4 Q) (le : Q ⊆ D) (xd : x ∈ D) : P (!b) D := by
  by_contra no
  obtain ⟨E,hasE,eq⟩ := a.cover h sub q le no
  rw [Bool.not_not] at hasE eq
  have xm : x ∈ E ∩ s b := (mem_union.mp
    (eq ▸ (mem_union_left E xd) : x ∈ Q ∪ (E ∩ s b))).resolve_left
      (fun m => Finset.disjoint_left.mp (h b).1.disj xs (sub m))
  obtain ⟨f,e⟩ := hasE.occupants (h b).1.left
  exact off _ f (e.symm ▸ hasE.1) xm

/-- A single reference partition and a five inside the carrier suffice.
No quantification over other states is needed to form a row. -/
def Player (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (x : V) :=
  ∃ b D, P.name G r x = some (b,D) ∧
    (∀ v ∈ D, v ≠ x → G.Adj x v) ∧
    ∃ F, F ⊆ D ∧ G.IsNClique 5 F ∧ x ∈ F ∧ Permitted G F x

theorem player_of_mobile (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (mob : P.mobile G s b x) (rx : Release G (s b) x) : P.Player G r x := by
  have c : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
  exact ⟨b,_,read_name m br cs mob rx,(recorded m cs mob rx).2,_,
    insert_subset (mem_carrier.mpr (.inr c)) (contained G _),
    (rx.face m cs.1).four.insert c,mem_insert_self _ _,mob.2.2⟩

theorem Player.only (p : P.Player G r w) (br : P.Best G r)
    (cs : P.With G r s) (a : P.has G s b D) (dw : w ∈ D) :
    P.name G r w = some (!b,D) := by
  obtain ⟨_,_,n,_⟩ := p
  have ar := cs.transfer (show P.With G r r from ⟨br.1,rfl⟩) a
  unfold name at n ⊢
  split
  · rename_i e
    exact congrArg some (e.unique e.exists.choose_spec ⟨by simpa using ar,dw⟩)
  simp_all

/-- At any release the reference row alone decides mobility. -/
theorem mobile_iff (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (rx : Release G (s b) x) :
    P.mobile G s b x ↔ P.Player G r x ∧ ∃ D, P.name G r x = some (b,D) := by
  refine ⟨fun mob => ⟨player_of_mobile m br cs mob rx,_,read_name m br cs mob rx⟩,?_⟩
  rintro ⟨p,D,n⟩
  have off : P.clear G s b x := by
    intro R f mark hx
    have key : P.has G s b (carrier G R) := ⟨mark,R,f,rfl⟩
    have eq := (Prod.mk.inj (Option.some.inj (n.symm.trans
      (p.only br cs key (contained G R hx))))).1
    exact (show b ≠ !b by cases b <;> decide) eq
  obtain ⟨i,A,code,all,_⟩ := p
  obtain ⟨e,rfl⟩ := Prod.mk.inj (Option.some.inj (code.symm.trans n))
  subst i
  have seen : P.has G r (!b) A ∧ x ∈ A := name_spec code
  obtain ⟨mark,R,f,eq⟩ := With.transfer (show P.With G r r from ⟨br.1,rfl⟩) cs seen.1
  subst A
  have same := rx.identify m cs.1 f seen.2
  subst R
  refine ⟨off,mark,?_⟩
  intro v out hit
  have c : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
  rw [erase_insert c.outside] at hit
  exact (all _ (mem_carrier.mpr (.inr hit)) (fun e => out (mem_insert.mpr (.inl e)))).symm

/-- Every player occupying the support passes the five-clique test. -/
theorem insertion (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (p : P.Player G r w) (hw : w ∈ anchors G (s (!b)) x) :
    Free G (insert w ((s b).erase x)) := by
  have key := (recorded m cs mob rx).1
  have code := p.only br cs key (contained G _ hw)
  rw [Bool.not_not] at code
  by_contra no
  obtain ⟨R,sub,q⟩ := four_of_activation ((cs.1 b).1.left.mono (erase_subset _ _)) no
  have inc : R ⊆ (s b).erase x := sub.trans (filter_subset ..)
  have side := inc.trans (erase_subset x (s b))
  have c : Completes G R w := fun _ h => (mem_anchors.mp (sub h)).2
  have mem : w ∈ carrier G R := mem_carrier.mpr (.inr c)
  by_cases mark : P b (carrier G R)
  · have d : P.has G s b (carrier G R) := ⟨mark,R,⟨side,q,w,c⟩,rfl⟩
    have eq := (Prod.mk.inj (Option.some.inj (code.symm.trans (p.only br cs d mem)))).1
    exact (show b ≠ !b by cases b <;> decide) eq
  obtain ⟨E,h,eq⟩ := (a.transfer br cs).cover cs.1 side q (contained G R) mark
  have away := (mem_anchors.mp hw).1
  have we : w ∈ E := (mem_inter.mp ((mem_union.mp
    (eq ▸ mem_union_left E mem : w ∈ R ∪ (E ∩ s (!b)))).resolve_left
      (fun z => Finset.disjoint_right.mp (cs.1 b).1.disj away (side z)))).1
  have other := p.only br cs h we
  rw [Bool.not_not] at other
  have same := (Prod.mk.inj (Option.some.inj (code.symm.trans other))).2
  have xe : x ∈ E := same ▸ mem_carrier.mpr (.inr fun _ z => (mem_anchors.mp z).2)
  have xr : x ∈ R := (mem_union.mp (eq ▸ mem_union_right (carrier G R) xe :
    x ∈ R ∪ (E ∩ s (!b)))).resolve_right
      (fun u => Finset.disjoint_left.mp (cs.1 b).1.disj rx.1 (mem_inter.mp u).2)
  exact notMem_erase _ _ (inc xr)

/-- Once a release is clear, even one insertion suffices for mobility.
If x were forbidden, every other departure would be permitted. -/
theorem mobile_of_insertion (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.With G r s) (rx : Release G (s b) x) (off : P.clear G s b x)
    (hw : w ∈ anchors G (s (!b)) x) (ok : Free G (insert w ((s b).erase x))) :
    P.mobile G s b x := by
  let Q := anchors G (s (!b)) x
  have f := rx.face m cs.1
  have hit : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have five := f.four.insert hit
  have mark (D : Finset V) (sub : insert x Q ⊆ D) : P (!b) D :=
    (a.transfer br cs).forced cs.1 off rx.1 f.sub f.four
      ((subset_insert _ _).trans sub) (sub (mem_insert_self _ _))
  by_cases h : Permitted G (insert x Q) x
  · exact ⟨off,mark _ (insert_subset (mem_carrier.mpr (.inr hit)) (contained G Q)),h⟩
  have wq : w ∈ insert x Q := mem_insert_of_mem hw
  apply mobile_of_trial m br cs rx off (w := w)
  refine ⟨hw,ok,?_,mark _ ?_⟩
  · exact fun v out completes => by
      by_contra miss
      exact hit.outside ((permission_unique m five (mem_insert_self _ _) wq h
        (fun a => miss (a v out completes))).symm ▸ hw)
  intro v hv
  apply mem_carrier.mpr
  by_cases e : v = w
  · subst v
    exact .inr fun u hu => five.isClique wq (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm
  exact .inl (mem_erase.mpr ⟨e,hv⟩)

#print axioms mobile_iff
#print axioms mobile_of_insertion
#print axioms choose
#print axioms insertion
end ThreeEdges.Support.Policy
