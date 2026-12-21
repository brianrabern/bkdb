import DisjointSix.Kernels

/-! ## Reverse.Cores -/

section
/-! Core members of a six-clique. At most one member is a tip. -/
open Finset
namespace BK9.Reverse
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {Q R K P D : Finset V} {x y z : V} {X : Finset (Finset V)}

noncomputable def core (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact Q.filter fun x => ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R

omit [DecidableEq V] in
theorem in_core : x ∈ core G Q ↔ x ∈ Q ∧ ∀ R, G.IsNClique 6 R → Hit R Q → x ∈ R := by
  classical
  exact mem_filter

omit [DecidableEq V] in
theorem core_sub (G : SimpleGraph V) (Q : Finset V) : core G Q ⊆ Q :=
  fun _ h => (in_core.mp h).1

theorem Overlap.rest (ov : Overlap G) (c : G.IsNClique 6 Q)
    (b : G.IsNClique 6 R) (h : Hit R Q) (hx : x ∈ Q) (n : x ∉ R) :
    Q.erase x ⊆ R := by
  have e := ov _ _ b c h
  have u : R ∩ Q ⊆ Q.erase x := by
    intro v hv
    exact mem_erase.mpr ⟨by rintro rfl; exact n (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
  have a := eq_of_subset_of_card_le u (by rw [card_erase_of_mem hx,c.card_eq]; exact e)
  exact a ▸ inter_subset_left

theorem Overlap.tip (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : (Q \ core G Q).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xq,n⟩ := mem_sdiff.mp hx
  obtain ⟨yq,m⟩ := mem_sdiff.mp hy
  simp only [in_core,xq,yq,true_and] at n m
  push Not at n m
  obtain ⟨R,r,h,xr⟩ := n
  obtain ⟨K,k,g,yk⟩ := m
  by_contra ne
  have a := ov.rest c r h xq xr
  have b := ov.rest c k g yq yk
  have e := ov _ _ r k (ov.parts _ _ _ r c k h (fun e => g e.symm))
  have sub : R ∩ K ⊆ (Q.erase x).erase y := by
    intro t ht
    obtain ⟨tr,tk⟩ := mem_inter.mp ht
    refine mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr
      ⟨by rintro rfl; contradiction,?_⟩⟩
    by_contra tq
    refine f (insert t Q) (c.insert fun u hu => ?_)
    have tu : t ≠ u := by rintro rfl; contradiction
    by_cases ux : u = x
    · subst u
      exact k.isClique tk (b (mem_erase.mpr ⟨ne,xq⟩)) tu
    exact r.isClique tr (a (mem_erase.mpr ⟨ux,hu⟩)) tu
  have d := e.trans (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,yq⟩),card_erase_of_mem xq,c.card_eq] at d
  contradiction

theorem Overlap.core_count (ov : Overlap G) (f : G.CliqueFree 7)
    (c : G.IsNClique 6 Q) : 5 ≤ (core G Q).card := by
  have := ov.tip f c
  have := card_sdiff_add_card_eq_card (core_sub G Q)
  have := c.card_eq
  omega

def Ambiguous (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ Q R, G.IsNClique 6 Q ∧ G.IsNClique 6 R ∧ Q ≠ R ∧ P ⊆ Q ∧ P ⊆ R

theorem Overlap.unique (ov : Overlap G) (c : G.IsNClique 6 Q) (hx : x ∈ Q) :
    ¬ Ambiguous G (Q.erase x) ↔ x ∈ core G Q := by
  have t : ∀ R, G.IsNClique 6 R → Q.erase x ⊆ R → x ∈ core G Q → Q = R := by
    intro R r s a
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase x).card by
      rw [card_erase_of_mem hx,c.card_eq]; decide)
    have b := (in_core.mp a).2 R r (fun e => disjoint_left.mp e (s hv) (mem_erase.mp hv).2)
    have u := insert_subset b s
    rw [insert_erase hx] at u
    exact eq_of_subset_of_card_le u (by rw [c.card_eq,r.card_eq])
  constructor
  · intro h
    refine in_core.mpr ⟨hx,fun R r hr => ?_⟩
    by_contra n
    exact h ⟨Q,R,c,r,by rintro rfl; contradiction,erase_subset ..,ov.rest c r hr hx n⟩
  · rintro a ⟨R,K,r,k,ne,s,u⟩
    exact ne ((t R r s a).symm.trans (t K k u a))

theorem Node.seen (ov : Overlap G) [DecidableRel G.Adj] (n : Node G D P)
    (c : G.IsNClique 6 Q) (h : Hit P Q) (hx : x ∈ Q) (hn : x ∉ D) :
    4 ≤ degIn G P x := by
  obtain ⟨s,b,K,k,t,_⟩ := n
  have u := ov K Q k c (fun e => h (e.mono_left t))
  have v := card_le_card (union_subset t (inter_subset_left (s₂ := Q)))
  rw [k.card_eq] at v
  have w := card_union_add_card_inter P (K ∩ Q)
  rw [b.card_eq] at w
  refine le_trans (show 4 ≤ (P ∩ (K ∩ Q)).card by omega) (card_le_card ?_)
  intro y hy
  obtain ⟨p,m⟩ := mem_inter.mp hy
  exact mem_anchors.mpr ⟨p,c.isClique hx (mem_inter.mp m).2
    (by rintro rfl; exact hn (s p))⟩

end BK9.Reverse

end

/-! ## Reverse.Stable -/

section
/-! Eliminate transient ambiguities by one additional minimum over Best
splits, before considering a terminal component. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

noncomputable def ambiguities (G : SimpleGraph V) (X : Finset (Finset V)) : ℕ := by
  classical
  exact (X.filter (Ambiguous G)).card

omit [DecidableRel G.Adj] in
theorem ambiguity (G : SimpleGraph V) (h : P ∉ Z) :
    ambiguities G (insert P Z) = ambiguities G Z + if @decide (Ambiguous G P)
      (Classical.propDecidable _) then 1 else 0 := by
  classical
  by_cases a : Ambiguous G P
  · simp [ambiguities,filter_insert,a,h]
  simp [ambiguities,filter_insert,a]

variable [Fintype V]

structure Stable (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Best G D X where
  least : ∀ D' X', Best G D' X' → ambiguities G X ≤ ambiguities G X'

theorem Minimum.stable (g : Minimum G) : ∃ D X, Stable G D X := by
  classical
  obtain ⟨D,X,h⟩ := g.best
  let S := (univ : Finset (Finset V × Finset (Finset V))).filter
    (fun p => Best G p.1 p.2)
  have t : (D,X) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨A,Y⟩,a,b⟩ := exists_min_image S (fun p => ambiguities G p.2) ⟨_,t⟩
  exact ⟨A,Y,(mem_filter.mp a).2,fun D X h => b (D,X) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem Stable.stays (s : Stable G D X) (b : Best G J X) : Stable G J X :=
  ⟨b,s.least⟩

theorem Marked.node (a : Marked G J y X Q E Z) : Q.erase y ∈ X :=
  a.marks ▸ mem_insert_self ..

theorem Marked.can (a : Marked G J y X Q E Z) (ov : Overlap G) (f : G.CliqueFree 7) :
    (E ∩ core G Q).Nonempty := by
  have l := card_le_card (union_subset a.sub (core_sub G Q))
  rw [a.whole.six.card_eq] at l
  have := ov.core_count f a.whole.six
  have := a.many
  have := card_union_add_card_inter E (core G Q)
  exact card_pos.mp (by omega)

theorem Marked.core_move (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (hz : z ∈ E ∩ core G Q) :
    y ∈ core G Q ∧ Stable G (J.erase z) (insert (Q.erase z) Z) := by
  classical
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  have b := a.moves _ ze
  have t := s.least _ _ b
  have fn := a.whole.fresh (a.sub ze) a.others
  have fy := a.whole.fresh a.present a.others
  have no := (ov.unique a.whole.six (a.sub ze)).mpr zc
  rw [a.marks,ambiguity G fy,ambiguity G fn] at t
  simp only [no,decide_false,Bool.false_eq_true,↓reduceIte,add_zero] at t
  have cy : ¬ Ambiguous G (Q.erase y) := by
    intro p
    simp [p] at t
  refine ⟨(ov.unique a.whole.six a.present).mp cy,b,fun D Y m => ?_⟩
  have e := s.least _ _ m
  rw [a.marks,ambiguity G fy] at e
  rw [ambiguity G fn]
  simpa [no,cy] using e

theorem Marked.is_core (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : y ∈ core G Q := by
  obtain ⟨z,hz⟩ := a.can ov f
  exact (a.core_move s ov hz).1

theorem Best.detect (b : Best G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (c : G.IsNClique 6 Q) (yq : y ∈ Q)
    (p : P ∈ X) (t : Hit P Q) :
    ∃ R E Z, Marked G (insert y D) y X R E Z ∧ R.erase y = P := by
  have ov := g.overlap f
  have y0 := mem_compl.mp (mem_removable.mp hy).1
  have b' : Best G ((insert y D).erase y) X := by rwa [erase_insert y0]
  have hy' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert y0]
  rcases b'.moves g f (mem_insert_self ..) hy' with ⟨E,o⟩|⟨R,E,Z,a⟩
  · have k := Node.seen ov (b.marks.nodes P p) c t yq y0
    have h : P ⊆ cut X := fun _ hv => mem_biUnion.mpr ⟨P,p,hv⟩
    have := k.trans (degIn_mono h y)
    have := o.miss
    omega
  refine ⟨R,E,Z,a,?_⟩
  obtain ⟨_,pc,K,k,u,_⟩ := b.marks.nodes P p
  have kr := ov.parts K Q R k c a.whole.six (fun d => t (d.mono_left u))
    (fun d => disjoint_left.mp d yq a.present)
  have h := ov K R k a.whole.six kr
  have l := card_le_card (union_subset u (inter_subset_left (s₂ := R)))
  rw [k.card_eq] at l
  have e := card_union_add_card_inter P (K ∩ R)
  rw [pc.card_eq] at e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ (K ∩ R)).card by omega)
  obtain ⟨xp,xkr⟩ := mem_inter.mp hx
  have ne : x ≠ y := by rintro rfl; exact y0 ((b.marks.nodes _ p).1 xp)
  exact b.marks.nodes.uniqueAt (mem_erase.mpr ⟨ne,(mem_inter.mp xkr).2⟩) a.node p xp

end BK9.Reverse

end

/-! ## Reverse.Fixed -/

section
/-! A moving mark has a unique fixed six-clique. If the release is
restricted, all members are cores and the omission has degree three. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

def Fixed (G : SimpleGraph V) (Q : Finset V) (X : Finset (Finset V)) : Prop :=
  G.IsNClique 6 Q ∧ ∃ y ∈ core G Q, Q.erase y ∈ X

omit [Fintype V] [DecidableRel G.Adj] in
theorem Fixed.eq (a : Fixed G Q X) (b : Fixed G R X) (ov : Overlap G)
    (n : Nodes G D X) (h : Hit Q R) : Q = R := by
  obtain ⟨c,x,u,p⟩ := a
  obtain ⟨d,y,v,r⟩ := b
  have xq := core_sub _ _ u
  have yr := core_sub _ _ v
  have s := ov _ _ c d h
  have l := card_union_add_card_inter Q R
  rw [c.card_eq,d.card_eq] at l
  have le := card_le_card (union_subset_union (erase_subset x Q) (erase_subset y R))
  have t := card_union_add_card_inter (Q.erase x) (R.erase y)
  rw [(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at t
  have e := (n _ p).unique (n _ r) (fun dj => by
    rw [card_union_of_disjoint dj,(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at le
    omega)
  by_contra ne
  exact (ov.unique c xq).mpr u ⟨Q,R,c,d,ne,erase_subset ..,e ▸ erase_subset ..⟩

theorem Marked.fixed (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : Fixed G Q X :=
  ⟨a.whole.six,y,a.is_core s ov f,a.node⟩

theorem Fixed.detect (a : Fixed G Q X) (s : Stable G D X)
    (g : Minimum G) (f : G.CliqueFree 7) (c : G.IsNClique 6 R) (h : Hit Q R)
    (yr : y ∈ R) (hy : y ∈ removable G Dᶜ 3) :
    ∃ E Z, Marked G (insert y D) y X Q E Z := by
  have ov := g.overlap f
  obtain ⟨x,t,p⟩ := a.2
  have h' : Hit (Q.erase x) R := by
    intro dj
    have e := card_le_card (union_subset_union (erase_subset x Q) (Subset.refl R))
    rw [card_union_of_disjoint dj,(unique_minus a.1 (core_sub _ _ t)).card_eq,c.card_eq] at e
    have k := card_union_add_card_inter Q R
    rw [a.1.card_eq,c.card_eq] at k
    have := ov _ _ a.1 c h
    omega
  obtain ⟨W,E,Z,m,e⟩ := s.toBest.detect g f hy c yr p h'
  have eq : Q = W := by
    by_contra ne
    exact (ov.unique a.1 (core_sub _ _ t)).mpr t
      ⟨Q,W,a.1,m.whole.six,ne,erase_subset ..,e ▸ erase_subset ..⟩
  exact ⟨E,Z,eq ▸ m⟩

theorem Marked.pure (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G (J.erase y)ᶜ y = 3) : core G Q = Q := by
  have ov := g.overlap f
  have yc := a.is_core s ov f
  apply Subset.antisymm (core_sub ..)
  intro u hu
  refine in_core.mpr ⟨hu,fun R c h => ?_⟩
  by_contra no
  have nr : ¬ R ⊆ Q := by
    intro sr
    have e := eq_of_subset_of_card_le sr (by rw [c.card_eq,a.whole.six.card_eq])
    exact no (e ▸ hu)
  obtain ⟨v,vr,vq⟩ := not_subset.mp nr
  have yr := (in_core.mp yc).2 R c h
  have vj : v ∉ J := fun m => vq (a.whole.trace R c h (mem_inter.mpr ⟨vr,m⟩))
  have vH := mem_compl.mpr (show v ∉ J.erase y by simp [vj])
  have rem := low_propagates (s.split.1.not_three g) hy d.le vH
    (c.isClique yr vr (by rintro rfl; exact vq a.present))
  obtain ⟨_,_,m⟩ := (a.fixed s ov f).detect s g f c (fun e => h e.symm) vr rem
  exact vq m.present

theorem Marked.release (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3) :
    y ∈ E ∩ core G Q ∧ 2 ≤ (E ∩ core G Q).card ∧
    (E = Q ∨ degIn G (J.erase y)ᶜ y = 3) ∧
    ∀ v ∈ E ∩ core G Q, Stable G (J.erase v) (insert (Q.erase v) Z) := by
  have ov := g.overlap f
  refine ⟨mem_inter.mpr ⟨a.self,a.is_core s ov f⟩,?_,?_,fun v hv => (a.core_move s ov hv).2⟩
  · rcases a.alt with eq|h
    · rw [eq,inter_eq_right.mpr (core_sub ..)]
      exact le_trans (by decide : 2 ≤ 5) (ov.core_count f a.whole.six)
    have e := s.toBest.charge g hy (h y a.self)
    rw [a.pure s g f hy e,inter_eq_left.mpr a.sub]
    exact a.many
  exact a.alt.imp_right fun w => s.toBest.charge g hy (w y a.self)

end BK9.Reverse

end

/-! ## Reverse.Faces -/

section
/-! Re-specialise the proofs in lean-a021/K6Free/{Marks,Witness,Repeats,
TwoWitnesses,PathSwap,Permitted}. The local hypotheses below replace
the lexicographic optimum and the global K₆ exclusion of that argument.
Only the lower-level lemmas independent of those hypotheses are imported
unchanged. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Face (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (y : V) (A R : Finset V) : Prop where
  feasible : Feasible G U y A R
  mark_clique : G.IsNClique 4 (markSet G R y) ∧
    ∀ v ∈ markSet G R y, degIn G (insert y R) v = 3
  mark_six : ∀ {p}, p ∈ markSet G R y → degIn G A p = 6
  mark_not_colOn : ∀ {p}, p ∈ markSet G R y → ¬ ColOn G (insert p A) 5
  outside : ∀ p ∈ markSet G R y, p ∉ A

variable [Fintype V] {U A R : Finset V} {y : V}

/- No edge leaves the mark inside `R + y`. -/
omit [Fintype V] in
theorem Face.mark_closed
    (ho : Face G U y A R) {q x : V} (hq : q ∈ markSet G R y) (hx : x ∈ insert y R)
    (hqx : G.Adj q x) : x ∈ markSet G R y := by
  obtain ⟨hQ, hQdeg⟩ := ho.mark_clique
  have hsub : (markSet G R y).erase q ⊆ anchors G (insert y R) q := by
    intro z hz
    obtain ⟨hzq, hzQ⟩ := mem_erase.mp hz
    exact mem_anchors.mpr ⟨markSet_subset hzQ, hQ.1 hq hzQ (Ne.symm hzq)⟩
  have hcard : (anchors G (insert y R) q).card ≤ ((markSet G R y).erase q).card := by
    rw [card_erase_of_mem hq, hQ.2]
    exact (hQdeg q hq).le
  have heq := eq_of_subset_of_card_le hsub hcard
  have : x ∈ (markSet G R y).erase q := heq ▸ mem_anchors.mpr ⟨hx, hqx⟩
  exact (mem_erase.mp this).2
/- A witness lies in `A`. -/
omit [Fintype V] in
theorem Face.witness_mem
    (ho : Face G U y A R) {p z u : V} (hz : z ∈ markSet G R y) (hzp : z ≠ p)
    (hu : Witness G U (markSet G R y) p u) : u ∈ A := by
  obtain ⟨huU, huQ, -, hadj⟩ := hu
  rw [← ho.1.union_insert_right] at huU
  rcases mem_union.mp huU with h | h
  · exact h
  · exact absurd (ho.mark_closed hz h (hadj z hz hzp).symm) huQ

/- **A-021 §2, first paragraph.**  In a 5-colouring of `A`, a witness `u` against `p` does not
supply its colour uniquely to any `z ∈ Q - p`: some other neighbour of `z` in `A` has the colour
of `u`. -/
theorem Face.witness_repeats (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p z u : V} (hp : p ∈ markSet G R y)
    (hz : z ∈ markSet G R y) (hzp : z ≠ p) (hu : Witness G U (markSet G R y) p u)
    {c : V → ℕ} (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    ∃ w ∈ anchors G A z, w ≠ u ∧ c w = c u := by
  by_contra huniq
  push Not at huniq
  have huA : u ∈ A := ho.witness_mem hz hzp hu
  obtain ⟨-, huQ, hup, hadj⟩ := hu
  obtain ⟨hQ, -⟩ := ho.mark_clique
  have hf := ho.1
  have hyA : y ∉ A := hf.notMem_left
  have hdis : Disjoint A R := hf.2.2.1
  have hQJ : markSet G R y ⊆ insert y R := markSet_subset
  -- `A` misses the mark
  have hAQ : ∀ x ∈ A, x ∉ markSet G R y := by
    intro x hxA hxQ
    rcases mem_insert.mp (hQJ hxQ) with rfl | h
    · exact hyA hxA
    · exact disjoint_left.mp hdis hxA h
  have hzA : z ∉ A := fun h => hAQ z h hz
  -- (a) at least four neighbours in `A`
  have h4 : 4 ≤ degIn G A u := by
    by_contra hlt
    have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 5).card := by
      rw [card_range]
      have h1 : ((anchors G A u).image c).card ≤ degIn G A u := card_image_le
      have h2 := card_insert_le (c u) ((anchors G A u).image c)
      omega
    obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hcard
    have hacu : a ≠ c u := fun h => hna (h ▸ mem_insert_self _ _)
    have hanb : ∀ w ∈ anchors G A u, c w ≠ a := fun w hw h =>
      hna (mem_insert_of_mem (mem_image.mpr ⟨w, hw, h⟩))
    refine ho.mark_not_colOn hz
      (colOn_of_free (v := z) (c := Function.update c u a) (a := c u) ?_ ?_ (hc1 u huA) ?_)
    · intro x hx
      have hxA : x ∈ A := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      by_cases h : x = u
      · subst h
        rw [Function.update_self]
        exact mem_range.mp ha
      · rw [Function.update_of_ne h]
        exact hc1 x hxA
    · intro x hx w hw hxw
      have hxA : x ∈ A := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have hwA : w ∈ A := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
      by_cases h1 : x = u
      · subst h1
        have h2 : w ≠ x := (G.ne_of_adj hxw).symm
        rw [Function.update_self, Function.update_of_ne h2]
        exact (hanb w (mem_anchors.mpr ⟨hwA, hxw⟩)).symm
      · by_cases h2 : w = u
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1]
          exact hanb x (mem_anchors.mpr ⟨hxA, hxw.symm⟩)
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hc2 x hxA w hwA hxw
    · intro w hw
      obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
      have hwA : w ∈ A := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
      by_cases h : w = u
      · subst h
        rw [Function.update_self]
        exact hacu
      · rw [Function.update_of_ne h]
        exact huniq w (mem_anchors.mpr ⟨hwA, hzw⟩) h
  -- (b) at least three neighbours in `T = R - Q`
  have h3 : 3 ≤ degIn G (R \ markSet G R y) u := by
    by_contra hlt
    set Q := markSet G R y with hQdef
    set T := R \ Q with hTdef
    have hTR : T ⊆ R := sdiff_subset
    have hpz : p ∈ Q.erase z := mem_erase.mpr ⟨hzp.symm, hp⟩
    set D := (Q.erase z).erase p with hDdef
    have hDcard : D.card = 2 := by
      rw [hDdef, card_erase_of_mem hpz, card_erase_of_mem hz, hQ.2]
    have hDQ : ∀ x ∈ D, x ∈ Q := fun x hx => (mem_erase.mp (mem_erase.mp hx).2).2
    -- no edge from the mark to `T`
    have hQT : ∀ q ∈ Q, ∀ x ∈ T, ¬ G.Adj q x := fun q hq x hx hqx =>
      (mem_sdiff.mp hx).2 (ho.mark_closed hq (mem_insert_of_mem (hTR hx)) hqx)
    have huT : u ∉ T := fun h => disjoint_left.mp hdis huA (hTR h)
    -- the three-colour side
    have hR1 : ColOn G (insert u T) 3 := by
      refine colOn_of_degIn_lt (v := u) ?_ ?_
      · rw [erase_insert huT]
        exact hf.2.2.2.2.mono hTR
      · rw [degIn_insert_self]
        exact not_le.mp hlt
    have hR2 : ColOn G (insert u T ∪ D) 3 := by
      refine colOn_union_of_degIn_lt hR1 D fun v hv => ?_
      have hsub : anchors G (insert u T ∪ D) v ⊆ insert u (D.erase v) := by
        intro x hx
        obtain ⟨hxm, hvx⟩ := mem_anchors.mp hx
        rcases mem_union.mp hxm with h | h
        · rcases mem_insert.mp h with rfl | h
          · exact mem_insert_self _ _
          · exact absurd hvx (hQT v (hDQ v hv) x h)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hvx).symm, h⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le u (D.erase v)
      have h3 : (D.erase v).card = 1 := by rw [card_erase_of_mem hv, hDcard]
      unfold degIn
      omega
    have hR3 : ColOn G (insert u T ∪ D ∪ {p}) 3 := by
      refine colOn_union_of_degIn_lt hR2 {p} fun v hv => ?_
      rw [mem_singleton] at hv
      subst hv
      have hsub : anchors G (insert u T ∪ D ∪ {v}) v ⊆ D := by
        intro x hx
        obtain ⟨hxm, hvx⟩ := mem_anchors.mp hx
        rcases mem_union.mp hxm with h | h
        · rcases mem_union.mp h with h | h
          · rcases mem_insert.mp h with rfl | h
            · exact absurd hvx.symm hup
            · exact absurd hvx (hQT v hp x h)
          · exact h
        · exact absurd (mem_singleton.mp h) (G.ne_of_adj hvx).symm
      have h1 := card_le_card hsub
      unfold degIn
      omega
    -- the five-colour side
    have hA' : ColOn G (insert z (A.erase u)) 5 := by
      refine colOn_of_free (v := z) (c := c) (a := c u) ?_ ?_ (hc1 u huA) ?_
      · intro x hx
        have := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        exact hc1 x (mem_erase.mp this).2
      · intro x hx w hw hxw
        have h1 := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have h2 := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
        exact hc2 x (mem_erase.mp h1).2 w (mem_erase.mp h2).2 hxw
      · intro w hw
        obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
        have h1 := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
        exact huniq w (mem_anchors.mpr ⟨(mem_erase.mp h1).2, hzw⟩) (mem_erase.mp h1).1
    -- together they colour `U`
    refine hU.1 ((colOn_union_add hA' hR3).mono ?_)
    intro x hx
    rw [← hf.union_insert_right] at hx
    rcases mem_union.mp hx with hxA | hxR
    · by_cases h : x = u
      · subst h
        exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨h, hxA⟩))
    · by_cases hxQ : x ∈ Q
      · by_cases h1 : x = z
        · subst h1
          exact mem_union_left _ (mem_insert_self _ _)
        · by_cases h2 : x = p
          · subst h2
            exact mem_union_right _ (mem_union_right _ (mem_singleton_self _))
          · exact mem_union_right _ (mem_union_left _ (mem_union_right _
              (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxQ⟩⟩)))
      · have hxR' : x ∈ R := by
          rcases mem_insert.mp hxR with rfl | h
          · exact absurd self_mem_markSet hxQ
          · exact h
        exact mem_union_right _ (mem_union_left _ (mem_union_left _
          (mem_insert_of_mem (mem_sdiff.mpr ⟨hxR', hxQ⟩))))
  -- (c) three neighbours on the mark, and the count
  have hQ3 : 3 ≤ degIn G (markSet G R y) u := by
    have hsub : (markSet G R y).erase p ⊆ anchors G (markSet G R y) u := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hxQ, hadj x hxQ hxp⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hp, hQ.2] at this
    exact this
  have hd1 : Disjoint A (R \ markSet G R y) :=
    disjoint_left.mpr fun x hxA hxT => disjoint_left.mp hdis hxA (mem_sdiff.mp hxT).1
  have hd2 : Disjoint (A ∪ (R \ markSet G R y)) (markSet G R y) := by
    rw [disjoint_left]
    intro x hx hxQ
    rcases mem_union.mp hx with h | h
    · exact hAQ x h hxQ
    · exact (mem_sdiff.mp h).2 hxQ
  have hsum := degIn_le_degree (G := G) (A ∪ (R \ markSet G R y) ∪ markSet G R y) u
  rw [degIn_union hd2, degIn_union hd1] at hsum
  have := hΔ u
  omega

/- All five colours occur on the six neighbours in `A` of each member of the mark. -/
omit [Fintype V] in
theorem Face.image_mark
    (ho : Face G U y A R) {q : V} (hq : q ∈ markSet G R y) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    (anchors G A q).image c = range 5 := by
  have hqA : q ∉ A := ho.outside q hq
  have := image_anchors_eq_range (G := G) (J := insert q A) (v := q) (c := c)
    (ho.mark_not_colOn hq)
    (by rw [erase_insert hqA]; exact hc1) (by rw [erase_insert hqA]; exact hc2)
  rwa [anchors_insert_self] at this

/- **A-021 §2.**  Two distinct witnesses with a common neighbour `z` on the mark have the same
colour in every 5-colouring of `A`, and they are the only neighbours of `z` in `A` whose colour
is repeated at `z`. -/
theorem Face.witnesses_same (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p p' z u v : V}
    (hp : p ∈ markSet G R y) (hp' : p' ∈ markSet G R y) (hz : z ∈ markSet G R y)
    (hzp : z ≠ p) (hzp' : z ≠ p') (hu : Witness G U (markSet G R y) p u)
    (hv : Witness G U (markSet G R y) p' v) (huv : u ≠ v) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    c u = c v ∧ ¬ G.Adj u v ∧
      ∀ w ∈ anchors G A z, (∃ x ∈ anchors G A z, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  have huA := ho.witness_mem hz hzp hu
  have hvA := ho.witness_mem hz hzp' hv
  have huN : u ∈ anchors G A z := mem_anchors.mpr ⟨huA, (hu.2.2.2 z hz hzp).symm⟩
  have hvN : v ∈ anchors G A z := mem_anchors.mpr ⟨hvA, (hv.2.2.2 z hz hzp').symm⟩
  have hru := ho.witness_repeats hU hΔ hp hz hzp hu hc1 hc2
  have hrv := ho.witness_repeats hU hΔ hp' hz hzp' hv hc1 hc2
  obtain ⟨h1, h2⟩ := repeat_unique (N := anchors G A z) (c := c) (k := 5)
    (ho.mark_six hz) (ho.image_mark hz hc1 hc2) huN hvN huv hru hrv
  exact ⟨h1, fun hadj => hc2 u huA v hvA hadj h1, h2⟩

/- **A-021 §2.**  There are no three distinct witnesses on one mark. -/
theorem Face.witness_le_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p₁ p₂ p₃ u₁ u₂ u₃ : V}
    (hp₁ : p₁ ∈ markSet G R y) (hp₂ : p₂ ∈ markSet G R y) (hp₃ : p₃ ∈ markSet G R y)
    (h₁ : Witness G U (markSet G R y) p₁ u₁) (h₂ : Witness G U (markSet G R y) p₂ u₂)
    (h₃ : Witness G U (markSet G R y) p₃ u₃) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    False := by
  obtain ⟨hQ, -⟩ := ho.mark_clique
  -- a member of the mark other than the three targets
  have hcard : (({p₁, p₂, p₃} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt (card_le_three) (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hz1 : z ≠ p₁ := fun h => hzn (by simp [h])
  have hz2 : z ≠ p₂ := fun h => hzn (by simp [h])
  have hz3 : z ≠ p₃ := fun h => hzn (by simp [h])
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨-, -, honly⟩ := ho.witnesses_same hU hΔ hp₁ hp₂ hz hz1 hz2 h₁ h₂ h12 hc1 hc2
  have hu3A := ho.witness_mem hz hz3 h₃
  have hu3N : u₃ ∈ anchors G A z := mem_anchors.mpr ⟨hu3A, (h₃.2.2.2 z hz hz3).symm⟩
  have hr3 := ho.witness_repeats hU hΔ hp₃ hz hz3 h₃ hc1 hc2
  obtain ⟨w, hw, hwu, hwc⟩ := hr3
  rcases honly u₃ hu3N ⟨w, hw, hwu, hwc⟩ with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/- A member of the mark other than two given ones. -/
omit [Fintype V] in
theorem Face.exists_third
    (ho : Face G U y A R) (p q : V) :
    ∃ z ∈ markSet G R y, z ≠ p ∧ z ≠ q := by
  obtain ⟨hQ, -⟩ := ho.mark_clique
  have hcard : (({p, q} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨z, hz, fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩

/- **A-021 §2.**  With witnesses against two distinct members, each witness has at least four
neighbours in `A`: otherwise it could change colour alone. -/
theorem Face.two_witness_four (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    4 ≤ degIn G A u := by
  by_contra hlt
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third p q
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨hsame, -, -⟩ := ho.witnesses_same hU hΔ hp hq hz hzp hzq hu hv huv hc1 hc2
  have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 5).card := by
    rw [card_range]
    have h1 : ((anchors G A u).image c).card ≤ degIn G A u := card_image_le
    have h2 := card_insert_le (c u) ((anchors G A u).image c)
    omega
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hcard
  have hacu : a ≠ c u := fun h => hna (h ▸ mem_insert_self _ _)
  obtain ⟨h1, h2⟩ := update_proper (u := u) hc1 hc2 (mem_range.mp ha) fun w hw h =>
    hna (mem_insert_of_mem (mem_image.mpr ⟨w, hw, h⟩))
  obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hp hq hz hzp hzq hu hv huv h1 h2
  rw [Function.update_self, Function.update_of_ne huv.symm] at hsame'
  exact hacu (hsame'.trans hsame.symm)

/- A witness has three neighbours on the mark, so its neighbours in `A` and in `T = R - Q`
number at most six. -/
theorem Face.witness_sum (hΔ : ∀ v, G.degree v ≤ 9) (ho : Face G U y A R) {p u : V}
    (hp : p ∈ markSet G R y) (hcard : (markSet G R y).card = 4)
    (hu : Witness G U (markSet G R y) p u) :
    degIn G A u + degIn G (R \ markSet G R y) u ≤ 6 := by
  have hf := ho.1
  have hQ3 : 3 ≤ degIn G (markSet G R y) u := by
    have hsub : (markSet G R y).erase p ⊆ anchors G (markSet G R y) u := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hxQ, hu.2.2.2 x hxQ hxp⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hp, hcard] at this
    exact this
  have hd1 : Disjoint A (R \ markSet G R y) :=
    disjoint_left.mpr fun x hxA hxT => disjoint_left.mp hf.2.2.1 hxA (mem_sdiff.mp hxT).1
  have hd2 : Disjoint (A ∪ (R \ markSet G R y)) (markSet G R y) := by
    rw [disjoint_left]
    intro x hx hxQ
    rcases mem_union.mp hx with h | h
    · rcases mem_insert.mp (markSet_subset hxQ) with rfl | h'
      · exact hf.notMem_left h
      · exact disjoint_left.mp hf.2.2.1 h h'
    · exact (mem_sdiff.mp h).2 hxQ
  have hsum := degIn_le_degree (G := G) (A ∪ (R \ markSet G R y) ∪ markSet G R y) u
  rw [degIn_union hd2, degIn_union hd1] at hsum
  have := hΔ u
  omega

/- **A-021 §2.**  With witnesses `u` against `p` and `v` against `q ≠ p`, the witness `v` has at
least two neighbours in `T = R - Q`.  Otherwise 3-colour `T`, give `u, p` one colour, `v, q`
another and a third member of `Q` the last; the fourth member takes the colour freed in `A`. -/
theorem Face.two_witness_T (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    2 ≤ degIn G (R \ markSet G R y) v := by
  by_contra hlt
  obtain ⟨hQ, -⟩ := ho.mark_clique
  have hf := ho.1
  have hdis : Disjoint A R := hf.2.2.1
  have huv := hu.ne_of_ne hv hp hpq
  have hu4 := ho.two_witness_four hU hΔ hp hq hpq hu hv
  have hus := ho.witness_sum hΔ hp hQ.2 hu
  set Q := markSet G R y with hQdef
  set T := R \ Q with hTdef
  have hTR : T ⊆ R := sdiff_subset
  -- the two remaining members of the mark
  have hqp : q ∈ Q.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  have hDcard : ((Q.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hqp, card_erase_of_mem hp, hQ.2]
  obtain ⟨z₁, z₂, hz12, hD⟩ := card_eq_two.mp hDcard
  have hmemD : ∀ x, x ∈ Q → x ≠ p → x ≠ q → x = z₁ ∨ x = z₂ := by
    intro x hxQ hxp hxq
    have : x ∈ ({z₁, z₂} : Finset V) := hD ▸ mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, hxQ⟩⟩
    rcases mem_insert.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton.mp h)
  have hz1D : z₁ ∈ (Q.erase p).erase q := hD ▸ mem_insert_self _ _
  have hz2D : z₂ ∈ (Q.erase p).erase q := hD ▸ mem_insert_of_mem (mem_singleton_self _)
  have hz1q := (mem_erase.mp hz1D).1
  have hz1p := (mem_erase.mp (mem_erase.mp hz1D).2).1
  have hz1Q := (mem_erase.mp (mem_erase.mp hz1D).2).2
  have hz2q := (mem_erase.mp hz2D).1
  have hz2p := (mem_erase.mp (mem_erase.mp hz2D).2).1
  have hz2Q := (mem_erase.mp (mem_erase.mp hz2D).2).2
  have huA := ho.witness_mem hz1Q hz1p hu
  have hvA := ho.witness_mem hz1Q hz1q hv
  -- colourings of the two sides
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨d, hd1, hd2⟩ := hf.2.2.2.2
  obtain ⟨hsame, hnadj, honly⟩ :=
    ho.witnesses_same hU hΔ hp hq hz2Q hz2p hz2q hu hv huv hc1 hc2
  -- basic non-memberships
  have hAQ : ∀ x ∈ A, x ∉ Q := by
    intro x hxA hxQ
    rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
    · exact hf.notMem_left hxA
    · exact disjoint_left.mp hdis hxA h
  have hAT : ∀ x ∈ A, x ∉ T := fun x hxA hxT => disjoint_left.mp hdis hxA (hTR hxT)
  have hQT : ∀ x ∈ Q, x ∉ T := fun x hxQ hxT => (mem_sdiff.mp hxT).2 hxQ
  have hnoQT : ∀ x ∈ Q, ∀ w ∈ T, ¬ G.Adj x w := fun x hx w hw hxw =>
    (mem_sdiff.mp hw).2 (ho.mark_closed hx (mem_insert_of_mem (hTR hw)) hxw)
  -- three colours for the small side
  have hcu : ((anchors G T u).image d).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T u).image d).card ≤ degIn G T u := card_image_le
    omega
  obtain ⟨βu, hβu, hβu'⟩ := exists_notMem_of_card hcu
  have hcv : (insert βu ((anchors G T v).image d)).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T v).image d).card ≤ degIn G T v := card_image_le
    have h2 := card_insert_le βu ((anchors G T v).image d)
    omega
  obtain ⟨βv, hβv, hβv'⟩ := exists_notMem_of_card hcv
  have hβuv : βv ≠ βu := fun h => hβv' (h ▸ mem_insert_self _ _)
  have hcg : (({βu, βv} : Finset ℕ)).card < (range 3).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨γ, hγ, hγ'⟩ := exists_notMem_of_card hcg
  have hγu : γ ≠ βu := fun h => hγ' (by simp [h])
  have hγv : γ ≠ βv := fun h => hγ' (by simp [h])
  -- build the colouring vertex by vertex
  have hT1 : ∀ w ∈ T, d w < 3 := fun w hw => hd1 w (hTR hw)
  have hT2 : ∀ w ∈ T, ∀ w' ∈ T, G.Adj w w' → d w ≠ d w' := fun w hw w' hw' =>
    hd2 w (hTR hw) w' (hTR hw')
  obtain ⟨e₁, h11, h12, h1u, h1T⟩ := extend_colouring (x := u) (a := βu) (hAT u huA) hT1 hT2
    (mem_range.mp hβu) (fun w hw h => hβu' (mem_image.mpr ⟨w, hw, h⟩))
  have hv1 : v ∉ insert u T := by
    rw [mem_insert]
    rintro (h | h)
    · exact huv h.symm
    · exact hAT v hvA h
  obtain ⟨e₂, h21, h22, h2v, h2S⟩ := extend_colouring (x := v) (a := βv) hv1 h11 h12
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hvw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · exact absurd hvw.symm hnadj
      · rw [h1T w h]
        exact fun h' => hβv' (mem_insert_of_mem (mem_image.mpr ⟨w, mem_anchors.mpr ⟨h, hvw⟩, h'⟩)))
  have h2u : e₂ u = βu := by rw [h2S u (mem_insert_self _ _), h1u]
  have hp2 : p ∉ insert v (insert u T) := by
    simp only [mem_insert]
    rintro (h | h | h)
    · exact hAQ v hvA (h ▸ hp)
    · exact hAQ u huA (h ▸ hp)
    · exact hQT p hp h
  obtain ⟨e₃, h31, h32, h3p, h3S⟩ := extend_colouring (x := p) (a := βu) hp2 h21 h22
    (mem_range.mp hβu) (by
      intro w hw
      obtain ⟨hwS, hpw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h2v]
        exact hβuv
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hpw.symm hu.2.2.1
        · exact absurd hpw (hnoQT p hp w h))
  have h3u : e₃ u = βu := by
    rw [h3S u (mem_insert_of_mem (mem_insert_self _ _)), h2u]
  have h3v : e₃ v = βv := by rw [h3S v (mem_insert_self _ _), h2v]
  have hq3 : q ∉ insert p (insert v (insert u T)) := by
    simp only [mem_insert]
    rintro (h | h | h | h)
    · exact hpq h.symm
    · exact hAQ v hvA (h ▸ hq)
    · exact hAQ u huA (h ▸ hq)
    · exact hQT q hq h
  obtain ⟨e₄, h41, h42, h4q, h4S⟩ := extend_colouring (x := q) (a := βv) hq3 h31 h32
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hqw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h3p]
        exact hβuv.symm
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hqw.symm hv.2.2.1
        · rcases mem_insert.mp h with rfl | h
          · rw [h3u]
            exact hβuv.symm
          · exact absurd hqw (hnoQT q hq w h))
  have h4u : e₄ u = βu := by
    rw [h4S u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), h3u]
  have h4v : e₄ v = βv := by rw [h4S v (mem_insert_of_mem (mem_insert_self _ _)), h3v]
  have h4p : e₄ p = βu := by rw [h4S p (mem_insert_self _ _), h3p]
  have hz4 : z₁ ∉ insert q (insert p (insert v (insert u T))) := by
    simp only [mem_insert]
    rintro (h | h | h | h | h)
    · exact hz1q h
    · exact hz1p h
    · exact hAQ v hvA (h ▸ hz1Q)
    · exact hAQ u huA (h ▸ hz1Q)
    · exact hQT z₁ hz1Q h
  obtain ⟨e₅, h51, h52, -, -⟩ := extend_colouring (x := z₁) (a := γ) hz4 h41 h42
    (mem_range.mp hγ) (by
      intro w hw
      obtain ⟨hwS, hzw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h4q]
        exact hγv.symm
      · rcases mem_insert.mp h with rfl | h
        · rw [h4p]
          exact hγu.symm
        · rcases mem_insert.mp h with rfl | h
          · rw [h4v]
            exact hγv.symm
          · rcases mem_insert.mp h with rfl | h
            · rw [h4u]
              exact hγu.symm
            · exact absurd hzw (hnoQT z₁ hz1Q w h))
  have hR'' : ColOn G (insert z₁ (insert q (insert p (insert v (insert u T))))) 3 :=
    ⟨e₅, h51, h52⟩
  -- the five-colour side
  have hz2A : z₂ ∉ A := fun h => hAQ z₂ h hz2Q
  have hA'' : ColOn G (insert z₂ ((A.erase u).erase v)) 5 := by
    refine colOn_of_free (v := z₂) (c := c) (a := c u) ?_ ?_ (hc1 u huA) ?_
    · intro x hx
      have := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      exact hc1 x (mem_erase.mp (mem_erase.mp this).2).2
    · intro x hx w hw hxw
      have h1 := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have h2 := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
      exact hc2 x (mem_erase.mp (mem_erase.mp h1).2).2 w (mem_erase.mp (mem_erase.mp h2).2).2 hxw
    · intro w hw hwc
      obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
      have h1 := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
      have hwv := (mem_erase.mp h1).1
      have hwu := (mem_erase.mp (mem_erase.mp h1).2).1
      have hwA := (mem_erase.mp (mem_erase.mp h1).2).2
      have huN : u ∈ anchors G A z₂ := mem_anchors.mpr ⟨huA, (hu.2.2.2 z₂ hz2Q hz2p).symm⟩
      rcases honly w (mem_anchors.mpr ⟨hwA, hzw⟩) ⟨u, huN, Ne.symm hwu, hwc.symm⟩ with h | h
      · exact hwu h
      · exact hwv h
  -- together they colour `U`
  refine hU.1 ((colOn_union_add hA'' hR'').mono ?_)
  intro x hx
  rw [← hf.union_insert_right] at hx
  rcases mem_union.mp hx with hxA | hxR
  · by_cases h1 : x = u
    · subst h1
      exact mem_union_right _ (by simp)
    · by_cases h2 : x = v
      · subst h2
        exact mem_union_right _ (by simp)
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxA⟩⟩))
  · by_cases hxQ : x ∈ Q
    · by_cases h1 : x = p
      · subst h1
        exact mem_union_right _ (by simp)
      · by_cases h2 : x = q
        · subst h2
          exact mem_union_right _ (by simp)
        · rcases hmemD x hxQ h1 h2 with rfl | rfl
          · exact mem_union_right _ (by simp)
          · exact mem_union_left _ (mem_insert_self _ _)
    · have hxR' : x ∈ R := by
        rcases mem_insert.mp hxR with rfl | h
        · exact absurd self_mem_markSet hxQ
        · exact h
      have hxT : x ∈ T := mem_sdiff.mpr ⟨hxR', hxQ⟩
      exact mem_union_right _ (by simp [hxT])

/- **A-021 §2.**  With witnesses against two distinct members, each has exactly two neighbours in
`T` and exactly four in `A`. -/
theorem Face.two_witness_exact (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    degIn G A u = 4 ∧ degIn G A v = 4 := by
  obtain ⟨hQ, -⟩ := ho.mark_clique
  have h1 := ho.two_witness_four hU hΔ hp hq hpq hu hv
  have h2 := ho.two_witness_four hU hΔ hq hp hpq.symm hv hu
  have h3 := ho.two_witness_T hU hΔ hp hq hpq hu hv
  have h4 := ho.two_witness_T hU hΔ hq hp hpq.symm hv hu
  have h5 := ho.witness_sum hΔ hp hQ.2 hu
  have h6 := ho.witness_sum hΔ hq hQ.2 hv
  omega

/- A vertex of `U` outside the mark that is adjacent to a member of the mark lies in `A`. -/
omit [Fintype V] in
theorem Face.mem_left_of_adj
    (ho : Face G U y A R) {z t : V} (hz : z ∈ markSet G R y)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (hzt : G.Adj z t) : t ∈ A := by
  rw [← ho.1.union_insert_right] at ht
  rcases mem_union.mp ht with h | h
  · exact h
  · exact absurd (ho.mark_closed hz h hzt) htQ

/- **A-021 §2, the extra option.**  A common neighbour of the mark does not see both witnesses. -/
theorem Face.common_not_both (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {p q u v t : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (htadj : ∀ x ∈ markSet G R y, G.Adj t x) :
    ¬ (G.Adj u t ∧ G.Adj v t) := by
  rintro ⟨hut, hvt⟩
  obtain ⟨hQ, -⟩ := ho.mark_clique
  have hf := ho.1
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third p q
  have huA := ho.witness_mem hz hzp hu
  have hvA := ho.witness_mem hz hzq hv
  have htA := ho.mem_left_of_adj hp ht htQ (htadj p hp).symm
  have htu : t ≠ u := (G.ne_of_adj hut).symm
  have htv : t ≠ v := (G.ne_of_adj hvt).symm
  obtain ⟨hu4, hv4⟩ := ho.two_witness_exact hU hΔ hp hq hpq hu hv
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨hsame, hnadj, -⟩ := ho.witnesses_same hU hΔ hp hq hz hzp hzq hu hv huv hc1 hc2
  have hab : c t ≠ c u := hc2 t htA u huA hut.symm
  -- sizes of the neighbourhoods off the path
  have hNu : ((anchors G A u).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hut⟩)]
    have : (anchors G A u).card = 4 := hu4
    omega
  have hNv : ((anchors G A v).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hvt⟩)]
    have : (anchors G A v).card = 4 := hv4
    omega
  have hNt : (((anchors G A t).erase u).erase v).card ≤ 3 := by
    have hAQ : Disjoint A (markSet G R y) := by
      rw [disjoint_left]
      intro x hxA hxQ
      rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
      · exact hf.notMem_left hxA
      · exact disjoint_left.mp hf.2.2.1 hxA h
    have h4 : 4 ≤ degIn G (markSet G R y) t := by
      have hsub : markSet G R y ⊆ anchors G (markSet G R y) t := fun x hx =>
        mem_anchors.mpr ⟨hx, htadj x hx⟩
      have := card_le_card hsub
      rw [hQ.2] at this
      exact this
    have hsum := degIn_le_degree (G := G) (A ∪ markSet G R y) t
    rw [degIn_union hAQ] at hsum
    have := hΔ t
    have huN : u ∈ anchors G A t := mem_anchors.mpr ⟨huA, hut.symm⟩
    have hvN : v ∈ (anchors G A t).erase u :=
      mem_erase.mpr ⟨huv.symm, mem_anchors.mpr ⟨hvA, hvt.symm⟩⟩
    rw [card_erase_of_mem hvN, card_erase_of_mem huN]
    have : (anchors G A t).card = degIn G A t := rfl
    omega
  -- (ii) the colour of `t` is free at `u` off the path; same at `v`
  have key : ∀ {p' q' u' v' : V}, p' ∈ markSet G R y → q' ∈ markSet G R y → p' ≠ q' →
      Witness G U (markSet G R y) p' u' → Witness G U (markSet G R y) q' v' → u' ∈ A →
      G.Adj u' t → ((anchors G A u').erase t).card = 3 → c t ≠ c u' →
      ∀ w ∈ A, G.Adj u' w → w ≠ t → c w ≠ c t := by
    intro p' q' u' v' hp' hq' hpq' hu' hv' hu'A hu't hcard hab' w hw hu'w hwt hwc
    have huv' := hu'.ne_of_ne hv' hp' hpq'
    obtain ⟨z', hz', hz'p, hz'q⟩ := ho.exists_third p' q'
    obtain ⟨hsame', -, -⟩ :=
      ho.witnesses_same hU hΔ hp' hq' hz' hz'p hz'q hu' hv' huv' hc1 hc2
    have hlt : (insert (c u') (((anchors G A u').erase t).image c)).card < (range 5).card := by
      rw [card_range]
      have h1 : (((anchors G A u').erase t).image c).card ≤ 3 := hcard ▸ card_image_le
      have h2 := card_insert_le (c u') (((anchors G A u').erase t).image c)
      omega
    obtain ⟨b', hb', hnb'⟩ := exists_notMem_of_card hlt
    have hb'u : b' ≠ c u' := fun h => hnb' (h ▸ mem_insert_self _ _)
    have hb't : b' ≠ c t := by
      intro h
      exact hnb' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwt, mem_anchors.mpr ⟨hw, hu'w⟩⟩, hwc.trans h.symm⟩))
    obtain ⟨h1, h2⟩ := update_proper (u := u') hc1 hc2 (mem_range.mp hb') (by
      intro x hx hxc
      by_cases hxt : x = t
      · exact hb't (hxt ▸ hxc).symm
      · exact hnb' (mem_insert_of_mem (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxt, hx⟩, hxc⟩)))
    obtain ⟨hsame'', -, -⟩ :=
      ho.witnesses_same hU hΔ hp' hq' hz' hz'p hz'q hu' hv' huv' h1 h2
    rw [Function.update_self, Function.update_of_ne huv'.symm] at hsame''
    exact hb'u (hsame''.trans hsame'.symm)
  have hUo : ∀ w ∈ A, G.Adj u w → w ≠ t → c w ≠ c t :=
    key hp hq hpq hu hv huA hut hNu hab
  have hVo : ∀ w ∈ A, G.Adj v w → w ≠ t → c w ≠ c t :=
    key hq hp hpq.symm hv hu hvA hvt hNv (hsame ▸ hab)
  -- (i) the colour of `u` is free at `t` off the path
  have hTo : ∀ w ∈ A, G.Adj t w → w ≠ u → w ≠ v → c w ≠ c u := by
    intro w hw htw hwu hwv hwc
    have hlt : (insert (c t) ((((anchors G A t).erase u).erase v).image c)).card
        < (range 5).card := by
      rw [card_range]
      have h1 : ((((anchors G A t).erase u).erase v).image c).card ≤ 3 :=
        card_image_le.trans hNt
      have h2 := card_insert_le (c t) ((((anchors G A t).erase u).erase v).image c)
      omega
    obtain ⟨a', ha', hna'⟩ := exists_notMem_of_card hlt
    have ha't : a' ≠ c t := fun h => hna' (h ▸ mem_insert_self _ _)
    have ha'u : a' ≠ c u := by
      intro h
      exact hna' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, mem_anchors.mpr ⟨hw, htw⟩⟩⟩,
          hwc.trans h.symm⟩))
    -- recolour `t`, then `u`
    obtain ⟨h1, h2⟩ := update_proper (u := t) hc1 hc2 (mem_range.mp ha') (by
      intro x hx hxc
      by_cases hxu : x = u
      · exact ha'u (hxu ▸ hxc).symm
      · by_cases hxv : x = v
        · exact ha'u ((hxv ▸ hxc).symm.trans hsame.symm)
        · exact hna' (mem_insert_of_mem (mem_image.mpr
            ⟨x, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩, hxc⟩)))
    obtain ⟨h3, h4⟩ := update_proper (u := u) (a := c t) h1 h2 (hc1 t htA) (by
      intro x hx
      obtain ⟨hxA, hux⟩ := mem_anchors.mp hx
      by_cases hxt : x = t
      · subst hxt
        rw [Function.update_self]
        exact ha't
      · rw [Function.update_of_ne hxt]
        exact hUo x hxA hux hxt)
    obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hp hq hz hzp hzq hu hv huv h3 h4
    rw [Function.update_self, Function.update_of_ne huv.symm, Function.update_of_ne htv.symm]
      at hsame'
    exact hab (hsame'.trans hsame.symm)
  -- the swapped colouring
  let c₂ : V → ℕ := fun x => if x = t then c u else if x = u ∨ x = v then c t else c x
  have e_t : c₂ t = c u := by simp [c₂]
  have e_u : c₂ u = c t := by simp [c₂, htu.symm]
  have e_v : c₂ v = c t := by simp [c₂, htv.symm]
  have e_o : ∀ x, x ≠ t → x ≠ u → x ≠ v → c₂ x = c x := fun x h1 h2 h3 => by simp [c₂, h1, h2, h3]
  have h21 : ∀ x ∈ A, c₂ x < 5 := by
    intro x hx
    by_cases h1 : x = t
    · rw [h1, e_t]; exact hc1 u huA
    · by_cases h2 : x = u
      · rw [h2, e_u]; exact hc1 t htA
      · by_cases h3 : x = v
        · rw [h3, e_v]; exact hc1 t htA
        · rw [e_o x h1 h2 h3]; exact hc1 x hx
  have half : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → (x = t ∨ x = u ∨ x = v) → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw hcase
    rcases hcase with rfl | rfl | rfl
    · by_cases h2 : w = u
      · rw [h2, e_t, e_u]; exact hab.symm
      · by_cases h3 : w = v
        · rw [h3, e_t, e_v]; exact hab.symm
        · rw [e_t, e_o w (G.ne_of_adj hxw).symm h2 h3]
          exact (hTo w hw hxw h2 h3).symm
    · by_cases h1 : w = t
      · rw [h1, e_u, e_t]; exact hab
      · by_cases h3 : w = v
        · exact absurd (h3 ▸ hxw) hnadj
        · rw [e_u, e_o w h1 (G.ne_of_adj hxw).symm h3]
          exact (hUo w hw hxw h1).symm
    · by_cases h1 : w = t
      · rw [h1, e_v, e_t]; exact hab
      · by_cases h2 : w = u
        · exact absurd (h2 ▸ hxw).symm hnadj
        · rw [e_v, e_o w h1 h2 (G.ne_of_adj hxw).symm]
          exact (hVo w hw hxw h1).symm
  have h22 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw
    by_cases hx' : x = t ∨ x = u ∨ x = v
    · exact half x hx w hw hxw hx'
    · by_cases hw' : w = t ∨ w = u ∨ w = v
      · exact (half w hw x hx hxw.symm hw').symm
      · push Not at hx' hw'
        rw [e_o x hx'.1 hx'.2.1 hx'.2.2, e_o w hw'.1 hw'.2.1 hw'.2.2]
        exact hc2 x hx w hw hxw
  -- at `p`, both `t` and `v` have a repeated colour in `c`
  have hvp : G.Adj v p := hv.2.2.2 p hp hpq
  have hvN : v ∈ anchors G A p := mem_anchors.mpr ⟨hvA, hvp.symm⟩
  have htN : t ∈ anchors G A p := mem_anchors.mpr ⟨htA, (htadj p hp).symm⟩
  have hrv := ho.witness_repeats hU hΔ hq hp hpq hv hc1 hc2
  obtain ⟨w', hw'N, hw'v, hw'c⟩ := ho.witness_repeats hU hΔ hq hp hpq hv h21 h22
  rw [e_v] at hw'c
  have hw't : w' ≠ t := by
    rintro rfl
    rw [e_t] at hw'c
    exact hab hw'c.symm
  have hw'u : w' ≠ u := by
    rintro rfl
    exact hu.2.2.1 (mem_anchors.mp hw'N).2.symm
  rw [e_o w' hw't hw'u hw'v] at hw'c
  have hrt : ∃ w ∈ anchors G A p, w ≠ t ∧ c w = c t := ⟨w', hw'N, hw't, hw'c⟩
  obtain ⟨heq, -⟩ := repeat_unique (N := anchors G A p) (c := c) (k := 5)
    (ho.mark_six hp) (ho.image_mark hp hc1 hc2) htN hvN htv hrt hrv
  exact hab (heq.trans hsame.symm)

/- **A-021 §2.**  Among any three members of the mark, one is permitted. -/
theorem Face.exists_permitted_three (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) {X : Finset V} (hX : X ⊆ markSet G R y)
    (h3 : 3 ≤ X.card) : ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp h3
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨u₃, hu₃⟩ := exists_witness_of_not_permitted (hX h3) (hno p₃ h3)
  exact ho.witness_le_two hU hΔ (hX h1) (hX h2) (hX h3) hu₁ hu₂ hu₃
    (hu₁.ne_of_ne hu₂ (hX h1) h12) (hu₁.ne_of_ne hu₃ (hX h1) h13)
    (hu₂.ne_of_ne hu₃ (hX h2) h23)

/- **A-021 §2.**  If the mark has a unique common neighbour, among any two members one is
permitted. -/
theorem Face.exists_permitted_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) (huc : UniqueCommon G U (markSet G R y))
    {X : Finset V} (hX : X ⊆ markSet G R y) (h2 : 2 ≤ X.card) :
    ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, h1, h2, h12⟩ := one_lt_card_iff.mp h2
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨t, ht, htu⟩ := huc
  have ha1 : G.Adj u₁ t := by
    by_contra hna
    exact hno p₁ h1 ⟨hX h1, Or.inr ⟨t, p₂, u₁, u₂, ht, htu, hX h2, h12.symm, hu₁, hu₂, hna⟩⟩
  have ha2 : G.Adj u₂ t := by
    by_contra hna
    exact hno p₂ h2 ⟨hX h2, Or.inr ⟨t, p₁, u₂, u₁, ht, htu, hX h1, h12, hu₂, hu₁, hna⟩⟩
  exact ho.common_not_both hU hΔ (hX h1) (hX h2) h12 hu₁ hu₂ ht.1 ht.2.1 ht.2.2 ⟨ha1, ha2⟩

theorem Face.exists_permitted (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Face G U y A R) :
    ∃ p ∈ markSet G R y, Permitted G U (markSet G R y) p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique
  exact ho.exists_permitted_three hU hΔ Subset.rfl (by rw [hQ.2]; norm_num)

omit [Fintype V] in
theorem Face.markSet_subset_univ (ho : Face G U y A R) : markSet G R y ⊆ U := by
  intro x hx
  rw [← ho.1.union_insert_right]
  exact mem_union_right _ (markSet_subset hx)

end BK9.Reverse

end

/-! ## Reverse.Active -/

section
/-! Local hypotheses for permitting departures. Ordinary means that a
vertex belongs to none of the fixed groups. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R A E : Finset V} {y x p z : V} {X : Finset (Finset V)}

def Member (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ Q, Fixed G Q X ∧ x ∈ Q

def Touch (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ v, Member G X v ∧ G.Adj x v

structure Block (G : SimpleGraph V) [DecidableRel G.Adj] (H Q : Finset V) : Prop where
  sub : Q ⊆ H
  four : G.IsNClique 4 Q
  tight : ∀ x ∈ Q, degIn G H x = 3

theorem Block.closed (a : Block G D Q) (hx : x ∈ Q) (hy : y ∈ D)
    (h : G.Adj x y) : y ∈ Q := by
  have u : anchors G Q x ⊆ anchors G D x := filter_subset_filter _ a.sub
  have l : degIn G D x ≤ degIn G Q x := by
    have := clique_deg a.four hx
    rw [a.tight _ hx]
    omega
  have e := eq_of_subset_of_card_le u l
  have m : y ∈ anchors G Q x := by rw [e]; exact mem_anchors.mpr ⟨hy,h⟩
  exact (mem_anchors.mp m).1

theorem Block.mark_eq (b : Block G D Q) (hy : y ∈ Q) : markSet G (D.erase y) y = Q := by
  apply Subset.antisymm
  · intro v hv
    rcases mem_insert.mp hv with rfl|ha
    · exact hy
    obtain ⟨h,e⟩ := mem_anchors.mp ha
    exact b.closed hy (mem_erase.mp h).2 e
  · intro v hv
    by_cases h : v = y
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_erase.mpr ⟨h,b.sub hv⟩,
        b.four.isClique hy hv (Ne.symm h)⟩)

variable [Fintype V]

def Active (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∃ y D R, Face G univ y D R ∧ Q = markSet G R y

theorem Stable.ordinary (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    ∃ E, Ordinary G (insert y D) y X E := by
  have n := mem_compl.mp (mem_removable.mp hy).1
  have s' : Stable G ((insert y D).erase y) X := by rwa [erase_insert n]
  have h' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert n]
  rcases s'.toBest.moves g f (mem_insert_self ..) h' with h|⟨Q,E,Z,a⟩
  · exact h
  exact False.elim (no ⟨Q,a.fixed s' (g.overlap f) f,a.present⟩)

theorem Stable.low (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    degIn G Dᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧ degIn G D y = 6 := by
  obtain ⟨_,o⟩ := s.ordinary g f hy no
  have hi := o.full
  rw [degIn_insert_self] at hi
  have h := (s.split.1.feasible hy).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at h
  have := s.split.1.degree g hy
  exact ⟨by omega,o.miss,hi⟩

theorem Block.rem (b : Block G Dᶜ Q) (s : Split G D) (g : Minimum G)
    (hx : x ∈ Q) : x ∈ removable G Dᶜ 3 := by
  obtain ⟨v,hv⟩ := s.2
  have vq : v ∈ Q := by
    by_contra no
    have sub : Q ⊆ Dᶜ.erase v :=
      fun u hu => mem_erase.mpr ⟨by grind,b.sub hu⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hv).2
    have r : Set.MapsTo c Q (range 3) := fun _ h => mem_range.mpr (hc _ (sub h))
    have i : Set.InjOn c Q := by
      intro a h u k eq
      by_contra ne
      exact ha _ (sub h) _ (sub k) (b.four.isClique h k ne) eq
    have := card_le_card_of_injOn c r i
    rw [b.four.card_eq,card_range] at this
    omega
  by_cases e : v = x
  · exact e ▸ hv
  exact low_propagates (s.not_three g) hv (b.tight _ vq).le (b.sub hx)
    (b.four.isClique vq hx e)

theorem Block.active (b : Block G Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (no : ∀ v ∈ Q, ¬ Member G X v) : Active G Q := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [b.four.card_eq]; decide)
  have eq := b.mark_eq hv
  refine ⟨v,D,Dᶜ.erase v,⟨s.split.1.feasible (b.rem s.split.1 g hv),?_,?_,?_,?_⟩,eq.symm⟩
  · rw [eq,insert_erase (b.sub hv)]
    exact ⟨b.four,b.tight⟩
  · rw [eq]
    exact fun h => (s.low g f (b.rem s.split.1 g h) (no _ h)).2.2
  · rw [eq]
    exact fun h => s.split.1.not_five g (b.rem s.split.1 g h)
  · rw [eq]
    exact fun x hx => mem_compl.mp (b.sub hx)

end BK9.Reverse

end
