import FollowRow

/-! # Matching all changes between two positions of a sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w y z : V} {D E : Finset V} {K : Holds V}

noncomputable def records (P : Policy V) (G : SimpleGraph V) (r : Sides V) (v : V) :=
  fun i => P.key G r i v

variable (sel : P.Selected G r K)
include sel

theorem record_count (path : ReflTransGen (P.Move G r K b) s t)
    (i : Bool → Key V) :
    ((s b).filter fun v => P.records G r v = i).card =
    ((t b).filter fun v => P.records G r v = i).card := by
  classical
  induction path with
  | refl => rfl
  | @tail a c _ step ih =>
    obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := step
    have xs := d.witness.sub d.mem
    have ws := (mem_anchors.mp d.hit).1
    have out := Finset.disjoint_right.mp (d.cur.1.1.1 b).1.disj ws
    have eq : P.records G r w = P.records G r x :=
      funext (same_visit sel.best d.cur.1.1 xs ws next.1.1)
    refine ih.trans ?_
    simp only [exchange,↓reduceIte,filter_insert,eq]
    conv_lhs => rw [← insert_erase xs,filter_insert]
    split <;> simp [out]

variable (m : Reverse.Minimum G)
include m

theorem moved_domain (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) (xs : x ∈ s b) (xt : x ∉ t b) :
    ∃ D, P.Domain G r K b D {x} s := by
  induction path with
  | refl => exact (xt xs).elim
  | @tail a c p step ih =>
    by_cases xa : x ∈ a b
    · obtain ⟨J,dec,W,v,w,d,rfl,next⟩ := step
      have eq : x = v := by
        by_contra ne
        exact xt (by simp [exchange,ne,xa])
      subst v
      have rx := d.source m
      by_cases clear : P.clear G a b x
      · obtain ⟨T,_,_,_,dom⟩ := sel.domain m d.cur (mem_singleton_self x)
          (by simpa using (show Release G (a b) x ∧ P.clear G a b x from ⟨rx,clear⟩))
        exact ⟨_,(dom.restrict subset_union_left).along m sel (sink _ p)⟩
      obtain ⟨T,_,_,dom⟩ := sel.paired m d.cur (mem_singleton_self x)
        (by simpa [Row] using rx) (d.movable.resolve_left clear) clear
      exact ⟨_,(dom.restrict subset_union_left).along m sel (sink _ p)⟩
    exact ih xa

omit m in
theorem Domain.merge (a : P.Domain G r K b D {x} s) (c : P.Domain G r K b E {w} t)
    (eq : P.records G r w = P.records G r x) (ws : w ∉ s b) :
    P.Domain G r K b D {w,x} s := by
  have same {i L} (h : P.has G r i L) : w ∈ L ↔ x ∈ L := by
    have k : P.key G r i w = P.key G r i x := congrFun eq i
    exact ⟨fun hw => (mem_key.mp (k.le (mem_key.mpr ⟨h,hw⟩))).2,
      fun hx => (mem_key.mp (k.ge (mem_key.mpr ⟨h,hx⟩))).2⟩
  have xx := mem_singleton_self x
  have ww := mem_singleton_self w
  refine ⟨a.cur,?_,?_,?_⟩
  · rcases a.roster with ⟨pl,n⟩ | ⟨A,e,d,h⟩
    · obtain ⟨d,xd⟩ := name_spec (n _ xx)
      have pw : P.Player G r w := by
        rcases c.roster with ⟨p,_⟩ | ⟨L,l,f,k⟩
        · exact p _ ww
        exact (two_records sel.best l f ((same l).mp (k _ ww).2.1)
          ((same f).mp (k _ ww).2.2) (pl _ xx)).elim
      have nw := pw.only sel.best ⟨sel.best.1,rfl⟩ d ((same d).mpr xd)
      simp only [Bool.not_not] at nw
      exact .inl (by simp [pw,nw,pl _ xx,n _ xx])
    have wx := (same e).mpr (h _ xx).2.1
    have wd := (same d).mpr (h _ xx).2.2
    have big : Large G w := by
      rcases c.roster with ⟨p,_⟩ | ⟨L,l,f,k⟩
      · exact (two_records sel.best e d wx wd (p _ ww)).elim
      exact (k _ ww).1
    exact .inr ⟨A,e,d,by simp [big,wx,wd,(h _ xx).1,(h _ xx).2.1,(h _ xx).2.2]⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | k
    · exact c.loose _ ww
    exact a.loose _ k
  intro v hv vs
  exact a.release _ ((mem_insert.mp hv).resolve_left (fun e => ws (e ▸ vs))) vs

omit m in
/-- Pair changed names by their two records. Only the multiplicities
and the availability of singleton domains matter. -/
theorem match_by_records
    (counts : ∀ i, ((s b).filter fun v => P.records G r v = i).card =
      ((t b).filter fun v => P.records G r v = i).card)
    (left : ∀ v ∈ s b, v ∉ t b → ∃ D, P.Domain G r K b D {v} s)
    (right : ∀ v ∈ t b, v ∉ s b → ∃ D, P.Domain G r K b D {v} t) :
    ∃ p : V → V, Set.InjOn p (↑(t b) : Set V) ∧ ∀ v ∈ t b,
      (p v = v ∧ v ∈ s b) ∨
      (v ∉ s b ∧ p v ∈ s b ∧ p v ∉ t b ∧
        ∃ D, P.Domain G r K b D {v,p v} s) := by
  classical
  let key := P.records G r
  let block (a : Sides V) (i : Bool → Key V) := (a b).filter fun v => key v = i
  let fresh (i) := block t i \ block s i
  let gone (i) := block s i \ block t i
  have size (i) : (fresh i).card = (gone i).card := by
    have h : (block s i).card = (block t i).card := counts i
    have u := card_sdiff_add_card_inter (block t i) (block s i)
    have v := card_sdiff_add_card_inter (block s i) (block t i)
    rw [inter_comm] at v
    unfold fresh gone
    omega
  let e (i) : ↥(fresh i) ≃ ↥(gone i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,size])
  let p (v) := if k : v ∈ fresh (key v) then (e (key v) ⟨v,k⟩).val else v
  have mem (v) (vt : v ∈ t b) : v ∈ fresh (key v) ↔ v ∉ s b := by
    simp [fresh,block,vt]
  have old {v} (h : v ∈ s b) : p v = v := by simp [p,fresh,block,h]
  have new {v} (h : v ∈ fresh (key v)) : p v ∈ s b ∧ p v ∉ t b ∧ key (p v) = key v := by
    have k : p v ∈ gone (key v) := by
      unfold p
      rw [dite_eq_left h]
      exact (e (key v) ⟨v,h⟩).property
    obtain ⟨a,c⟩ := mem_sdiff.mp k
    obtain ⟨i,j⟩ := mem_filter.mp a
    exact ⟨i,fun q => c (mem_filter.mpr ⟨q,j⟩),j⟩
  refine ⟨p,?_,?_⟩
  · intro v vt w wt eq
    change v ∈ t b at vt
    change w ∈ t b at wt
    by_cases vs : v ∈ s b
    · rw [old vs] at eq
      by_cases ws : w ∈ s b
      · exact eq.trans (old ws)
      exact ((new ((mem w wt).mpr ws)).2.1 (eq ▸ vt)).elim
    have a := (mem v vt).mpr vs
    by_cases ws : w ∈ s b
    · rw [old ws] at eq
      exact ((new a).2.1 (eq.symm ▸ wt)).elim
    have c := (mem w wt).mpr ws
    have same := (new a).2.2.symm.trans ((congrArg key eq).trans (new c).2.2)
    have inj (i j) (ij : i = j) (hv : v ∈ fresh i) (hw : w ∈ fresh j)
        (r : (e i ⟨v,hv⟩).val = (e j ⟨w,hw⟩).val) : v = w := by
      subst j
      exact congrArg Subtype.val ((e i).injective (Subtype.ext r))
    unfold p at eq
    rw [dite_eq_left a,dite_eq_left c] at eq
    exact inj _ _ same a c eq
  intro v vt
  by_cases vs : v ∈ s b
  · exact .inl ⟨old vs,vs⟩
  obtain ⟨ps,pt,same⟩ := new ((mem v vt).mpr vs)
  obtain ⟨D,d⟩ := left _ ps pt
  obtain ⟨E,c⟩ := right _ vt vs
  exact .inr ⟨vs,ps,pt,D,d.merge sel c same.symm vs⟩

/-- Match entrants to absentees in the same class. Common vertices
stay put, even if they left and reentered in between. -/
theorem match_positions (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ p : V → V, Set.InjOn p (↑(t b) : Set V) ∧ ∀ v ∈ t b,
      (p v = v ∧ v ∈ s b) ∨
      (v ∉ s b ∧ p v ∈ s b ∧ p v ∉ t b ∧
        ∃ D, P.Domain G r K b D {v,p v} s) := by
  have back : Sink (P.Move G r K b) t := fun _ k => (sink _ (path.trans k)).trans path
  exact match_by_records sel (record_count sel path)
    (fun _ => moved_domain sel m sink path) (fun _ => moved_domain sel m back (sink _ path))

#print axioms match_positions
end ThreeEdges.Support.Policy
