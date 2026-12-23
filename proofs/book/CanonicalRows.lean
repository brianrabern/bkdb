import SevenOrMore
import Initial

/-! # The same carriers supply the rows and the post-selection labels -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition

abbrev Id (V : Type) := Bool × Finset V
abbrev Code (V : Type) := Sum (Id V × Bool) V

/-- Only the subdivision of a six and the indexing of nonplayers
are left to choose. An unsplit six may put every player in one part. -/
structure Division (V : Type) where
  part : V → Bool
  other : V → V

variable {V : Type} [DecidableEq V] [Fintype V]
    (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (d : Division V)

def codes (i : Id V) : Finset (Code V) :=
  if i.2.card = 6 then {.inl (i,false),.inl (i,true)} else {.inl (i,false)}

omit [Fintype V] in
theorem in_codes {i j : Id V} {v : Bool} :
    Sum.inl (j,v) ∈ codes i ↔ j = i ∧ (v = false ∨ i.2.card = 6) := by
  unfold codes
  split <;> cases v <;> simp_all

noncomputable def index (v : V) : Code V := by
  classical
  exact if P.Player G r v then
    match P.name G r v with
    | some i => .inl (i,if i.2.card = 6 then d.part v else false)
    | none => .inr (d.other v)
  else .inr (d.other v)

noncomputable def rows : Rows V (Code V) (Id V) where
  index := P.index G r d
  side := Prod.fst
  carrier := Prod.snd
  codes := codes
  separate := by
    rintro i j (⟨k,v⟩ | u) a b
    · exact (in_codes.mp a).1.symm.trans (in_codes.mp b).1
    · unfold codes at a
      split at a <;> simp at a

noncomputable def frame : Frame V (Code V) (Id V) where
  rows := P.rows G r d
  keep s := P.upper G s = P.upper G r
  free := P.mobile G

variable {P G r} {s : Sides V} {b : Bool} {x w : V} {i : Id V}

theorem assigned :
    P.index G r d w ∈ codes i ↔ P.Player G r w ∧ P.name G r w = some i := by
  classical
  by_cases p : P.Player G r w
  · unfold index
    rw [ite_eq_left p]
    cases h : P.name G r w with
    | none => simp [codes,p]; split <;> simp
    | some j =>
      simp only [in_codes,p,true_and,Option.some.injEq]
      exact ⟨And.left,fun e => ⟨e,by subst j; split <;> simp_all⟩⟩
  simp [index,p,codes]
  split <;> simp

theorem mem_pool (X : Finset V) :
    w ∈ (P.rows G r d).pool i X ↔ w ∈ X ∧ P.Player G r w ∧ P.name G r w = some i := by
  rw [Rows.pool,mem_filter]
  exact and_congr_right fun _ => assigned d

variable (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)

include m br cs mob rx
theorem source :
    x ∈ (P.rows G r d).outside s (b,carrier G (anchors G (s (!b)) x)) :=
  (mem_pool d _).mpr ⟨rx.1,player_of_mobile m br cs mob rx,read_name m br cs mob rx⟩

theorem candidates :
    w ∈ (P.rows G r d).inside s (b,carrier G (anchors G (s (!b)) x)) ↔
      w ∈ anchors G (s (!b)) x ∧ P.Player G r w := by
  rw [Rows.inside,mem_pool]
  constructor
  · rintro ⟨own,p,n⟩
    have inside : w ∈ carrier G (anchors G (s (!b)) x) ∩ s (!b) := mem_inter.mpr ⟨(name_spec n).2,own⟩
    rw [(rx.face m cs.1).read (cs.1 b).1.right] at inside
    exact ⟨inside,p⟩
  rintro ⟨hw,p⟩
  have key := p.only br cs (recorded m cs mob rx).1 (contained G _ hw)
  rw [Bool.not_not] at key
  exact ⟨(mem_anchors.mp hw).1,p,key⟩

include a in
theorem direct :
    (P.frame G r d).test G s b x
      ((P.rows G r d).inside s (b,carrier G (anchors G (s (!b)) x))) := by
  have h := fun {w} => (candidates d m br cs mob rx (w := w)).mp
  refine ⟨fun _ hw => (h hw).1,?_⟩
  intro w hw
  have test := partner m br a cs mob rx (h hw).2 (h hw).1
  exact ⟨test.2.1,(keep_trial m br cs rx mob.1 test).2⟩

include a in
theorem large_count (big : 7 ≤ (carrier G (anchors G (s (!b)) x)).card) :
    let i := (b,carrier G (anchors G (s (!b)) x))
    ((P.rows G r d).outside s i).card ≤ i.2.card - 4 ∧
    i.2.card - 4 ≤ ((P.rows G r d).inside s i).card := by
  let Q := anchors G (s (!b)) x
  let D := carrier G Q
  let A := P.rows G r d
  let R := A.inside s (b,D)
  have f := rx.face m cs.1
  have size : Q.card = 4 := f.four.card_eq
  constructor
  · have sub : A.outside s (b,D) ⊆ D \ Q := by
      intro v hv
      obtain ⟨own,_,n⟩ := (mem_pool d _).mp hv
      exact mem_sdiff.mpr ⟨(name_spec n).2,fun h => Finset.disjoint_left.mp
        (cs.1 b).1.disj own (mem_anchors.mp h).1⟩
    apply (card_le_card sub).trans
    have k : (D \ Q).card + Q.card = D.card := card_sdiff_add_card_eq_card (contained G Q)
    change _ ≤ D.card - 4
    omega
  have hit : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have use (v) (hv : v ∈ Q) (ok : Permitted G (insert x Q) v) : v ∈ R := by
    have trial : P.trial G s b x v := by
      refine ⟨hv,seven_free m cs mob rx big hv,ok,?_⟩
      rw [unchanged f hit ok (recorded m cs mob rx).2]
      exact mob.2.1
    exact (candidates d m br cs mob rx).mpr ⟨hv,(trial_iff m br a cs mob rx hv).mp trial⟩
  change D.card - 4 ≤ R.card
  by_cases eight : 8 ≤ D.card
  · have all : Q ⊆ R := fun v hv => use v hv (eight_permission m cs rx eight hv)
    have cap : D.card ≤ 8 := (f.size m).2
    have := card_le_card all
    omega
  have few : (Q \ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨uq,out⟩ := mem_sdiff.mp hu
    obtain ⟨vq,away⟩ := mem_sdiff.mp hv
    exact permission_unique m (f.four.insert hit) (mem_insert_of_mem uq) (mem_insert_of_mem vq)
      (fun ok => out (use u uq ok)) (fun ok => away (use v vq ok))
  have h := card_sdiff_add_card_inter Q R
  have k := card_le_card (show Q ∩ R ⊆ R from inter_subset_right)
  omega

#print axioms direct
#print axioms large_count
end ThreeEdges.Support.Policy
