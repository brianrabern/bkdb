import DisjointSix.Reference
import DisjointSix.Exterior

/-! ## Outer.Exterior -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

open BK9.Hyper
theorem Opt.project (o : Opt G Q h A R) (g : Setting G Q) (m : Paired G (Live G Q (R \ Q))) :
    Projection G Q (R \ Q) (Live G Q (R \ Q)) := by
  let E := insert h A \ Q
  let B := R \ Q
  let P := Q \ Full G Q E
  have l := (o.layout g m).1
  have n : P.card ≤ 1 := (o.sparse g m).2
  have size : 7 ≤ (Full G Q E).card := by
    have f := card_le_card_sdiff_add_card (s := Q) (t := Full G Q E)
    rw [g.eight.card_eq] at f
    unfold P at n
    omega
  have no : ¬ Sol (edgeFam G E) Q (anchors G E) 5 := by
    intro c
    obtain ⟨S,s,p,k,b⟩ := g.force l.out c (show P ⊆ Q from sdiff_subset) (by omega)
    have a : Layout G Q E B S := {l with sub := s,size := k,sparse := p}
    have w := colOn_union_add b a.split.2.2
    rw [a.split.1] at w
    exact g.min.crit.1 w
  have can : ∃ v, Can (edgeFam G E) Q (anchors G E) 5 v := by
    refine ⟨h,can_eq.mpr (g.sol l.sub l.size ?_)⟩
    have eq : E.erase h ∪ (A ∩ Q) = A := by
      have := o.f.notMem_left
      ext; simp [E]; grind
    rw [eq]
    exact o.f.2.2.2.1
  have result (v) (r : Can (edgeFam G E) Q (anchors G E) 5 v) :
      deg (edgeFam G E) Q (anchors G E) v ≤ 6 ∧
      (deg (edgeFam G E) Q (anchors G E) v = 6 → Live G Q B v) := by
    have x := can_eq.mp r
    have ve : v ∈ E := by
      by_contra h
      rw [erase_eq_of_notMem h] at x
      exact no x
    have vn := mem_compl.mp (l.out ve)
    have k : (anchors G Q v).card ≤ 1 := g.min.childMinimal.degIn_eight_le_one Q g.eight v vn
    have u : P ∪ anchors G Q v ⊆ Q := union_subset sdiff_subset (filter_subset _ _)
    have z := card_union_le P (anchors G Q v)
    obtain ⟨S,s,p,b,c⟩ := g.force ((erase_subset v E).trans l.out) x u (by omega)
    have a : Layout G Q E B S := {l with sub := s,size := b,sparse := fun _ h => p (mem_union_left _ h)}
    have vs : v ∉ S := fun w => vn (s w)
    rw [g.degree_eq ve l.out s (fun _ h => p (mem_union_right _ h))]
    have eq : E.erase v ∪ S = (E ∪ S).erase v := by ext; simp; grind
    rw [eq] at c
    exact o.restore g m ve a c
  have eq : ext Q (R \ Q) = E := o.parts.1.symm
  constructor <;> rw [eq]
  · exact g.rows l.out
  · exact (o.frame g m).col
  · exact size
  · exact no
  · exact can
  · exact fun v r => (result v r).1
  exact fun v r => (result v r).2

theorem exterior : Exterior := by
  intro V _ _ G _ Q g
  obtain ⟨h,A,R,o⟩ := g.initial
  refine ⟨Live G Q,g.law,⟨R \ Q,h,A,R,o,rfl⟩,?_⟩
  rintro _ ⟨y,X,Y,b,rfl⟩ m
  exact b.project g m

theorem disjoint_of_inner (i : Inner) (g : Minimum G) (h : G.IsNClique 8 Q) :
    ∃ K, G.IsNClique 6 K ∧ Disjoint Q K :=
  disjoint_of_parts exterior i g h

end Moon

end

/-! ## MoonInner.Hall -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v : V}

def left (N : V → Finset V) (X : Finset V) : V → Finset V := fun i => N i \ X

def free (Q : Finset V) (N : V → Finset V) (X : Finset V) : Finset V :=
  Q.filter fun i => Disjoint (N i) X

def allowed (Q : Finset V) (N : V → Finset V) (c : V → ℕ) (a : Fin 5) : Finset V :=
  Q.filter fun i => a.val ∉ (N i).image c

theorem hall_fifth {c : V → ℕ} (rows : Rows Q N) (sz : 5 ≤ Q.card)
    (many : 2 ≤ (allowed Q N c 4).card)
    (f : Fin 4 ↪ V) (ok : ∀ a, f a ∈ allowed Q N c a.castSucc) :
    ∃ g : Fin 5 ↪ V, (∀ a, g a ∈ Q) ∧ ∀ a, ∀ x ∈ N (g a), c x ≠ a.val := by
  have hall : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion (allowed Q N c)).card := by
    intro s
    by_cases h : 3 ≤ s.card
    · have ss : Q ⊆ s.biUnion (allowed Q N c) := by
        intro i hi
        have hsz : ((N i).image c).card < (s.image Fin.val).card := by
          rw [card_image_of_injective _ Fin.val_injective]
          exact lt_of_le_of_lt (card_image_le.trans (rows.size i hi)) h
        obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card hsz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hi,nj⟩⟩
      exact (show s.card ≤ 5 by simpa using card_le_univ s).trans (sz.trans (card_le_card ss))
    by_cases hs : (4 : Fin 5) ∈ s
    · exact (show s.card ≤ 2 by omega).trans (many.trans (card_le_card
        (fun _ hi => mem_biUnion.mpr ⟨4,hs,hi⟩)))
    let g : {a // a ∈ s} → Fin 4 := fun a => ⟨a.val.val, by
      have ht : a.val ≠ 4 := fun e => hs (e ▸ a.property)
      omega⟩
    have gi : Function.Injective g := by
      intro a b he
      exact Subtype.ext (Fin.ext (congrArg (@Fin.val 4) he))
    have sub : (univ.image (⇑f ∘ g)) ⊆ s.biUnion (allowed Q N c) := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨a.val,a.property,ok (g a)⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ (f.injective.comp gi), card_univ, Fintype.card_coe] at hc
    exact hc
  obtain ⟨g,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (allowed Q N c)).mp hall
  exact ⟨⟨g,inj⟩,fun a => (mem_filter.mp (mem a)).1,
    fun a x hx e => (mem_filter.mp (mem a)).2 (mem_image.mpr ⟨x,hx,e⟩)⟩

theorem free_insert (rows : Rows Q N) (X : Finset V) (v : V) :
    (free Q N X).card ≤ (free Q N (insert v X)).card + 1 := by
  let T := free Q N X \ free Q N (insert v X)
  have ht : ∀ i ∈ T, i ∈ Q ∧ v ∈ N i := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨hq,hd⟩ := mem_filter.mp h1
    refine ⟨hq, Classical.byContradiction fun hn => h2 (mem_filter.mpr ⟨hq, ?_⟩)⟩
    exact disjoint_left.mpr fun x hx hx' =>
      disjoint_left.mp hd hx ((mem_insert.mp hx').resolve_left (fun e => hn (e ▸ hx)))
  have h1 : T.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    rows.sep _ (ht i hi).1 _ (ht j hj).1 v (ht i hi).2 (ht j hj).2
  have h2 := card_le_card (show free Q N X ⊆ free Q N (insert v X) ∪ T from by
    intro i hi
    by_cases h : i ∈ free Q N (insert v X)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact h2.trans ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))

end Moon.InnerProof

end

/-! ## MoonInner.Lift -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

abbrev side (E : Finset (Finset V)) (X : Finset V) := inside E (verts E \ X)

theorem glue (rows : Rows Q N) (sz : 5 ≤ Q.card)
    (many : 2 ≤ (free Q N X).card) (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (c : V → ℕ) (hc : ∀ x, c x < 4)
    (hc' : ∀ e ∈ E, Disjoint e X → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (f : Fin 4 ↪ V) (hf : ∀ a, f a ∈ Q)
    (hf' : ∀ a, ∀ x ∈ N (f a), x ∉ X → c x ≠ a.val) :
    Sol E Q N 5 := by
  let d : V → ℕ := fun x => if x ∈ X then 4 else c x
  refine ⟨d, fun x => ?_, fun e he => ?_, hall_fifth (c := d) rows sz ?_ f ?_⟩
  · unfold d
    split <;> have := hc x <;> omega
  · by_cases h : Disjoint e X
    · obtain ⟨a,ha,b,hb,ne⟩ := hc' e he h
      exact ⟨a,ha,b,hb,by simpa [d, disjoint_left.mp h ha, disjoint_left.mp h hb] using ne⟩
    obtain ⟨a,ha,hax⟩ := not_disjoint_iff.mp h
    obtain ⟨b,hb,hbx⟩ := not_subset.mp (hind e he)
    refine ⟨a,ha,b,hb,?_⟩
    simp only [d,ite_eq_left hax,ite_eq_right hbx]
    exact (hc b).ne'
  · refine many.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hq,hd⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hq,?_⟩
    rintro hh
    obtain ⟨x,hx,heq⟩ := mem_image.mp hh
    exact (hc x).ne (by simpa [d,disjoint_left.mp hd hx] using heq)
  · intro a
    refine mem_filter.mpr ⟨hf a,?_⟩
    intro hh
    obtain ⟨x,hx,heq⟩ := mem_image.mp hh
    simp only [d,Fin.val_castSucc] at heq
    split at heq
    · exact a.isLt.ne' heq
    · exact hf' a x hx (by assumption) heq

structure Choice (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (X : Finset V) : Prop where
  sz : 5 ≤ Q.card
  many : 3 ≤ (free Q N X).card
  indep : ∀ e ∈ E, ¬ e ⊆ X
  ex : ∃ d, Can (side E X) Q (left N X) 4 d

theorem Choice.fail (t : Choice E Q N X) (h : Bound E Q N) :
    ¬ Sol (side E X) Q (left N X) 4 := by
  rintro ⟨c,hc,he,f,hf,hf'⟩
  exact h.fail (glue h.rows t.sz ((by decide : 2 ≤ 3).trans t.many) t.indep c hc
    (fun e he' hd => he e (mem_inside.mpr ⟨he', fun _ hx =>
      mem_sdiff.mpr ⟨subset_verts he' hx,disjoint_left.mp hd hx⟩⟩)) f
    hf (fun a x hx nx => hf' a x (mem_sdiff.mpr ⟨hx,nx⟩)))

theorem Choice.lift (t : Choice E Q N X) (h : Bound E Q N)
    (hr : Can (side E X) Q (left N X) 4 v) : Can E Q N 5 v := by
  obtain ⟨c,hc,he,f,hf,hf'⟩ := hr
  refine glue (X := X) ?_ t.sz ?_ (fun e he' => t.indep e (mem_del.mp he').1)
    c hc ?_ f hf ?_
  · exact ⟨fun i hi => (card_le_card (erase_subset _ _)).trans (h.rows.size i hi),
      fun i hi j hj x hx hy => h.rows.sep i hi j hj x (mem_erase.mp hx).2 (mem_erase.mp hy).2⟩
  · refine ((by decide : 2 ≤ 3).trans t.many).trans (card_le_card ?_)
    intro i hi
    obtain ⟨hq,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hq,disjoint_left.mpr fun _ hx => disjoint_left.mp hd (mem_erase.mp hx).2⟩
  · intro e he' hd
    obtain ⟨hg,hn⟩ := mem_del.mp he'
    exact he e (mem_del.mpr ⟨mem_inside.mpr ⟨hg, fun _ hx =>
      mem_sdiff.mpr ⟨subset_verts hg hx,disjoint_left.mp hd hx⟩⟩,hn⟩)
  · intro a x hx nx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    exact hf' a x (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hm,nx⟩⟩)

theorem Choice.bind (t : Choice E Q N X) (h : Bound E Q N)
    (hr : Can (side E X) Q (left N X) 4 v) :
    ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X := by
  by_contra hn
  obtain ⟨c,hc,he,f,hf,hf'⟩ := hr
  refine h.fail (glue (X := insert v X) h.rows t.sz ?_ ?_ c hc ?_ f
    hf ?_)
  · have := free_insert h.rows X v
    have := t.many
    omega
  · intro e he' hs
    by_cases hv : v ∈ e
    · exact hn ⟨e,he',hv, fun _ hx => (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left
        (mem_erase.mp hx).1⟩
    exact t.indep e he' fun x hx => (mem_insert.mp (hs hx)).resolve_left fun h : x = v => hv (h ▸ hx)
  · intro e he' hd
    exact he e (mem_del.mpr ⟨mem_inside.mpr ⟨he', fun _ hx =>
      mem_sdiff.mpr ⟨subset_verts he' hx, fun hx' => disjoint_left.mp hd hx (mem_insert_of_mem hx')⟩⟩,
      fun hv => disjoint_left.mp hd hv (mem_insert_self _ _)⟩)
  · intro a x hx nx
    exact hf' a x (mem_erase.mpr ⟨fun e => nx (mem_insert.mpr (Or.inl e)),
      mem_sdiff.mpr ⟨hx,fun hm => nx (mem_insert_of_mem hm)⟩⟩)

end Moon.InnerProof

end

/-! ## MoonInner.Start -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

def Hot (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (v : V) : Prop :=
  Can E Q N 5 v ∧ deg E Q N v = 6

open Classical in
noncomputable def exceptions (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) :=
  (Q.biUnion N).filter (Hot E Q N)

structure Input (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop
    extends Bound E Q N where
  size : 7 ≤ Q.card
  few : (exceptions E Q N).card ≤ 1

theorem createInput (h : Bound E Q N) (sz : 7 ≤ Q.card)
    (hr : LowRows E Q N Q ∨ ∃ i ∈ Q, (N i).card ≤ 1 ∧ LowRows E Q N (Q.erase i)) :
    Input E Q N := by
  classical
  refine ⟨h,sz,?_⟩
  have aux : ∀ x ∈ exceptions E Q N, ∃ i ∈ Q, x ∈ N i ∧ ¬LowRows E Q N {i} := by
    intro x hx
    obtain ⟨hx,hc,hd⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    refine ⟨i,hi,hx,fun hl => ?_⟩
    have := hl i (mem_singleton_self _) x hx hc
    omega
  rcases hr with hl|⟨i,hi,hs,hl⟩
  · refine card_le_one.mpr fun x hx _ _ => ?_
    obtain ⟨_,hi,_,hn⟩ := aux x hx
    exact (hn fun _ h => hl _ ((mem_singleton.mp h).symm ▸ hi)).elim
  · refine (card_le_card ?_).trans hs
    intro x hx
    obtain ⟨j,hj,hx,hn⟩ := aux x hx
    by_cases he : j = i
    · exact he ▸ hx
    exact (hn fun _ h => hl _ ((mem_singleton.mp h).symm ▸ mem_erase.mpr ⟨he,hj⟩)).elim

def Good (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (X : Finset V) : Prop :=
  Choice E Q N X ∧ (∀ u ∈ exceptions E Q N, u ∉ X → 4 ≤ (free Q N X).card)

omit [DecidableEq V] in
theorem spare (rows : Rows Q N) (sz : 7 ≤ Q.card) (c : V → Fin 5) :
    ∃ a : Fin 5, 4 ≤ (Q.filter fun i => a ∉ (N i).image c).card := by
  by_contra! hn
  have hi : ∀ a : Fin 5, Q.card - 3 ≤ (Q.filter fun i => a ∈ (N i).image c).card := by
    intro a
    have := card_filter_add_card_filter_not (s := Q) fun i => a ∈ (N i).image c
    specialize hn a
    omega
  have h : 5 * (Q.card - 3) ≤ Q.card * 2 := by
    calc
      _ = ∑ _a : Fin 5, (Q.card - 3) := by simp
      _ ≤ ∑ a : Fin 5, (Q.filter fun i => a ∈ (N i).image c).card :=
        sum_le_sum fun a _ => hi a
      _ = ∑ i ∈ Q, ((N i).image c).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← card_filter]
        rw [show (univ.filter fun a => a ∈ (N i).image c) = (N i).image c by ext; simp]
      _ ≤ ∑ _i ∈ Q, 2 := sum_le_sum fun i hi => card_image_le.trans (rows.size i hi)
      _ = _ := by simp
  omega

theorem good_exists [Fintype V] (h : Input E Q N) : ∃ X, Good E Q N X := by
  obtain ⟨v,c,hc,he,f,hf,hf'⟩ := h.exists_can
  let d : V → Fin 5 := fun x => ⟨c x,hc x⟩
  obtain ⟨a,ha⟩ := spare h.rows h.size d
  let X := (univ.erase v).filter fun x => d x = a
  have nX : ∀ x, x ≠ v → x ∉ X → d x ≠ a := fun x hx hnx he =>
    hnx (mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem_univ x⟩,he⟩)
  have many : 4 ≤ (free Q N X).card := by
    refine ha.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm,disjoint_left.mpr fun x hx hx' =>
      hn (mem_image.mpr ⟨x,hx,(mem_filter.mp hx').2⟩)⟩
  refine ⟨X,⟨(by have := h.size; omega),(by omega),?_,v,?_⟩,fun _ _ _ => many⟩
  · intro e hg hs
    have hn : v ∉ e := fun hv => (mem_erase.mp (mem_filter.mp (hs hv)).1).1 rfl
    obtain ⟨x,hx,y,hy,hne⟩ := he e (mem_del.mpr ⟨hg,hn⟩)
    exact hne (congrArg Fin.val ((mem_filter.mp (hs hx)).2.trans (mem_filter.mp (hs hy)).2.symm))
  · have dh : ∀ x, ∃ i : Fin 4, d x ≠ a → a.succAbove i = d x := by
      intro x
      by_cases h : d x = a
      · exact ⟨0,fun hn => absurd h hn⟩
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq h
      exact ⟨i,fun _ => hi⟩
    choose g hg using dh
    refine ⟨fun x => (g x).val,fun x => (g x).isLt,?_,a.succAboveEmb.trans f,
      fun _ => hf _,?_⟩
    · intro e hx
      obtain ⟨hi,hn⟩ := mem_del.mp hx
      obtain ⟨he',hs⟩ := mem_inside.mp hi
      have aux : ∀ x ∈ e, a.succAbove (g x) = d x := fun x hx =>
        hg x (nX x (fun h : x = v => hn (h ▸ hx)) (mem_sdiff.mp (hs hx)).2)
      obtain ⟨x,hx,y,hy,hne⟩ := he e (mem_del.mpr ⟨he',hn⟩)
      refine ⟨x,hx,y,hy,fun heq => hne (congrArg Fin.val (show d x = d y from ?_))⟩
      rw [← aux x hx, ← aux y hy, Fin.ext heq]
    · intro i x hx heq
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      apply hf' (a.succAbove i) x (mem_erase.mpr ⟨hne,hx⟩)
      exact congrArg Fin.val (show d x = a.succAbove i by rw [← hg x (nX x hne hn), Fin.ext heq])

end Moon.InnerProof

end

/-! ## MoonInner.Trade -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

theorem Choice.drop (t : Choice E Q N X) (h : Input E Q N)
    (hr : Can (side E X) Q (left N X) 4 v) :
    v ∈ verts E \ X ∧ hdeg (side E X) v + 1 ≤ hdeg E v ∧
    deg (side E X) Q (left N X) v + 1 ≤ deg E Q N v := by
  obtain ⟨e,he,hv,hs⟩ := t.bind h.toBound hr
  have hvX : v ∉ X := fun hm => t.indep e he (by
    intro x hx
    by_cases h : x = v
    · exact h.symm ▸ hm
    exact hs (mem_erase.mpr ⟨h,hx⟩))
  have d : hdeg (side E X) v + 1 ≤ hdeg E v := hdeg_succ_le (inside_subset _ _) he
    (fun hh => edge_not_inside h.wf he hv hs (mem_inside.mp hh).2) hv
  refine ⟨mem_sdiff.mpr ⟨subset_verts he hv,hvX⟩, d, ?_⟩
  have eq : v ∈ Q.biUnion (left N X) ↔ v ∈ Q.biUnion N := by simp [left,hvX]
  unfold deg
  rw [if_congr eq rfl rfl]
  omega

theorem Choice.high (t : Choice E Q N X) (hM : Input E Q N)
    (hr : Can (side E X) Q (left N X) 4 v)
    (hd : deg (side E X) Q (left N X) v = 5) :
    Hot E Q N v ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X := by
  obtain ⟨_,_,hd'⟩ := t.drop hM hr
  have hcan := t.lift hM.toBound hr
  have h6 := hM.degree _ hcan
  obtain ⟨e, he, hv, hs⟩ := t.bind hM.toBound hr
  refine ⟨⟨hcan, by omega⟩, e, he, hv, hs, fun g hg hvg hge => ?_⟩
  by_contra hns
  have hsubset : (inside E (verts E \ X)).filter (fun f => v ∈ f)
      ⊆ ((E.filter fun f => v ∈ f).erase e).erase g := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hfE, hfs⟩ := mem_inside.mp hf1
    exact mem_erase.mpr ⟨fun h : f = g => hns (h ▸ hfs),
      mem_erase.mpr ⟨fun h : f = e => edge_not_inside hM.wf he hv hs (h ▸ hfs),
        mem_filter.mpr ⟨hfE, hf2⟩⟩⟩
  have hcard := card_le_card hsubset
  have hge' : g ∈ (E.filter fun f => v ∈ f).erase e :=
    mem_erase.mpr ⟨hge, mem_filter.mpr ⟨hg, hvg⟩⟩
  rw [card_erase_of_mem hge', card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩)] at hcard
  have h1 : hdeg E v ≤ hdeg (side E X) v + 1 := by
    have hh : v ∈ Q.biUnion (left N X) → v ∈ Q.biUnion N := by
      intro hm
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hm
      exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp hx).1⟩
    unfold deg at hd h6
    split at hd <;> split at h6 <;> first | omega | exact (by apply False.elim; apply ‹v ∉ Q.biUnion N›; exact hh (by assumption))
  have h5 : 5 ≤ hdeg E v := by
    unfold deg at hd'
    have hd5 := hd
    unfold deg at hd5
    split_ifs at hd' hd5 <;> omega
  unfold hdeg at h5
  unfold side hdeg at h1
  omega

theorem swap_good (hM : Input E Q N) (hX : Good E Q N X) {e : Finset V}
    (hr : Can (side E X) Q (left N X) 4 v) (hh : Hot E Q N v)
    (hs : e.erase v ⊆ X) (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X)
    (hw : w ∈ e) (hwv : w ≠ v) (hn : w ∉ exceptions E Q N) :
    Good E Q N (insert v (X.erase w)) := by
  classical
  have hind := hX.1.indep
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have mon : free Q N (insert v X) ⊆ free Q N (insert v (X.erase w)) := by
    intro i hi
    obtain ⟨hq,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hq,hd.mono_right (insert_subset_insert v (erase_subset _ _))⟩
  have alt : v ∈ exceptions E Q N ∨ (free Q N X).card ≤ (free Q N (insert v (X.erase w))).card := by
    by_cases hv : v ∈ Q.biUnion N
    · exact Or.inl (mem_filter.mpr ⟨hv,hh⟩)
    right
    refine (card_le_card ?_).trans (card_le_card mon)
    intro i hi
    obtain ⟨hq,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hq, disjoint_left.mpr fun x hx hx' => disjoint_left.mp hd hx
      ((mem_insert.mp hx').resolve_left fun he => hv (mem_biUnion.mpr ⟨i,hq,he ▸ hx⟩))⟩
  refine ⟨⟨hX.1.sz,?_,?_,w,?_⟩,?_⟩
  · rcases alt with h|h
    · have := hX.2 v h (mem_sdiff.mp (hX.1.drop hM hr).1).2
      have := free_insert hM.rows X v
      have := card_le_card mon
      omega
    exact hX.1.many.trans h
  · intro e' he' hsub'
    by_cases hve' : v ∈ e'
    · by_cases hee : e' = e
      · rcases mem_insert.mp (hsub' (hee ▸ hw)) with h | h
        · exact hwv h
        · exact (mem_erase.mp h).1 rfl
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wf e' he') hve'
        have h3 := (mem_insert.mp (hsub' h1)).resolve_left h2
        exact (mem_sdiff.mp (hoth e' he' hve' hee h1)).2 (mem_erase.mp h3).2
    · exact hind e' he' fun x hx =>
        (mem_erase.mp ((mem_insert.mp (hsub' hx)).resolve_left
          fun h : x = v => hve' (h ▸ hx))).2
  · unfold Can side at hr ⊢
    rw [del_inside] at hr ⊢
    have heq : (verts E \ insert v (X.erase w)).erase w = (verts E \ X).erase v := by
      ext x
      simp only [mem_erase, mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h => h3 (Or.inl h), h2, fun h => h3 (Or.inr ⟨h1, h⟩)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h : x = w => h3 (h ▸ hwX), h2, fun h => h.elim h1 fun h' => h3 h'.2⟩
    rw [heq]
    have hn' : Drop (left N (insert v (X.erase w))) w = Drop (left N X) v := by
      funext i
      ext x
      simp only [Drop,left,mem_erase,mem_sdiff,mem_insert]
      by_cases hx : x = w
      · subst x
        simp [hwX]
      tauto
    rw [hn']
    exact hr
  · intro u hu hu'
    rcases alt with h|h
    · exact (hu' (mem_insert.mpr (Or.inl (card_le_one.mp hM.few _ hu _ h)))).elim
    have ne : u ≠ w := fun he => hn (he ▸ hu)
    exact (hX.2 u hu (fun hm => hu' (mem_insert_of_mem (mem_erase.mpr ⟨ne,hm⟩)))).trans h

end Moon.InnerProof

end

/-! ## MoonInner.Opt -/

section
/- The high-count and reference-set arguments here and in Select adapt
   BK9.Hyper.XSelect to effective degrees and the exceptional contact. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

open Classical in
/-- The number of high vertices in `X`. -/
noncomputable def hotCount (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (X : Finset V) : ℕ :=
  (X.filter fun v => Hot E Q N v).card

theorem hotCount_swap_eq {X : Finset V} {v w : V} (hvX : v ∉ X) (hwX : w ∈ X) (hv : Hot E Q N v)
    (hw : Hot E Q N w) : hotCount E Q N (insert v (X.erase w)) = hotCount E Q N X := by
  classical
  unfold hotCount
  have hwm : w ∈ X.filter fun u => Hot E Q N u := mem_filter.mpr ⟨hwX, hw⟩
  have hvm : v ∉ (X.filter fun u => Hot E Q N u).erase w :=
    fun h => hvX (mem_filter.mp (mem_erase.mp h).2).1
  rw [filter_insert, ite_eq_left hv, filter_erase, card_insert_of_notMem hvm, card_erase_of_mem hwm]
  have := card_pos.mpr ⟨w, hwm⟩
  omega

theorem hotCount_swap_lt {X : Finset V} {v w : V} (hvX : v ∉ X) (hv : Hot E Q N v)
    (hw : ¬ Hot E Q N w) : hotCount E Q N X < hotCount E Q N (insert v (X.erase w)) := by
  classical
  unfold hotCount
  have hwm : w ∉ X.filter fun u => Hot E Q N u := fun h => hw (mem_filter.mp h).2
  have hvm : v ∉ X.filter fun u => Hot E Q N u := fun h => hvX (mem_filter.mp h).1
  rw [filter_insert, ite_eq_left hv, filter_erase, erase_eq_of_notMem hwm, card_insert_of_notMem hvm]
  omega

def Best1 (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (X : Finset V) :=
  Good E Q N X ∧ ∀ Y, Good E Q N Y → ∀ u ∈ exceptions E Q N, u ∈ Y → u ∈ X

def Best2 (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (X : Finset V) :=
  Best1 E Q N X ∧ ∀ Y, Best1 E Q N Y → hotCount E Q N Y ≤ hotCount E Q N X

def Best3 (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (X : Finset V) :=
  Best2 E Q N X ∧ ∀ Y, Best2 E Q N Y → (Active E X).card ≤ (Active E Y).card

theorem optimum [Fintype V] (h : Input E Q N) : ∃ X, Best3 E Q N X := by
  have h1 : ∃ X, Best1 E Q N X := by
    by_cases he : ∃ Y, Good E Q N Y ∧ ∃ u ∈ exceptions E Q N, u ∈ Y
    · obtain ⟨Y,hy,u,hu,hm⟩ := he
      exact ⟨Y,hy,fun _ _ v hv _ => (card_le_one.mp h.few u hu v hv) ▸ hm⟩
    obtain ⟨Y,hy⟩ := good_exists h
    exact ⟨Y,hy,fun Z hz v hv hm => (he ⟨Z,hz,v,hv,hm⟩).elim⟩
  have h2 : ∃ X, Best2 E Q N X :=
    exists_max_of (P := Best1 E Q N) (hotCount E Q N) univ (fun _ _ => subset_univ _) h1
  exact exists_min_of (P := Best2 E Q N) (fun X => (Active E X).card) univ
    (fun _ _ => subset_univ _) h2

theorem Best1.clean (hX : Best1 E Q N X) (hM : Input E Q N)
    (hr : Can (side E X) Q (left N X) 4 v) (hd : deg (side E X) Q (left N X) v = 5) :
    v ∉ Q.biUnion N := by
  classical
  intro hm
  obtain ⟨hh,e,he,hv,hs,hoth⟩ := hX.1.1.high hM hr hd
  have hv' : v ∈ exceptions E Q N := mem_filter.mpr ⟨hm,hh⟩
  obtain ⟨w,hw,hwv⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_, pick_spec (hM.wf e he) hv⟩
  have hn : w ∉ exceptions E Q N := fun hw' => hwv (card_le_one.mp hM.few w hw' v hv')
  have hy := swap_good hM hX.1 hr hh hs hoth hw hwv hn
  exact (mem_sdiff.mp (hX.1.1.drop hM hr).1).2 (hX.2 _ hy _ hv' (mem_insert_self _ _))

theorem Best2.swap (hX : Best2 E Q N X) (hM : Input E Q N) {e : Finset V}
    (hr : Can (side E X) Q (left N X) 4 v) (hh : Hot E Q N v)
    (hs : e.erase v ⊆ X) (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X)
    (hw : w ∈ e) (hwv : w ≠ v) (hn : w ∉ exceptions E Q N) :
    Hot E Q N w ∧ Best2 E Q N (insert v (X.erase w)) := by
  have h1 := swap_good hM hX.1.1 hr hh hs hoth hw hwv hn
  have h2 : Best1 E Q N (insert v (X.erase w)) := by
    refine ⟨h1,fun Y hy u hu hU => mem_insert_of_mem (mem_erase.mpr ⟨?_,hX.1.2 Y hy u hu hU⟩)⟩
    exact fun he => hn (he ▸ hu)
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX := (mem_sdiff.mp (hX.1.1.1.drop hM hr).1).2
  have hwH : Hot E Q N w := by
    by_contra hn'
    exact (hotCount_swap_lt hvX hh hn').not_ge (hX.2 _ h2)
  exact ⟨hwH,h2,fun Y hY => by rw [hotCount_swap_eq hvX hwX hh hwH]; exact hX.2 Y hY⟩

theorem Best2.tail (hX : Best2 E Q N X) (hM : Input E Q N) {e : Finset V}
    (hr : Can (side E X) Q (left N X) 4 v) (hh : Hot E Q N v)
    (hs : e.erase v ⊆ X) (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X)
    (hw : w ∈ e) (hwv : w ≠ v) : Hot E Q N w := by
  classical
  by_cases hn : w ∈ exceptions E Q N
  · exact (mem_filter.mp hn).2
  exact (hX.swap hM hr hh hs hoth hw hwv hn).1

theorem Best3.key (hX : Best3 E Q N X) (hM : Input E Q N) {X₀ : Finset V} {v' : V}
    (hAct : Active E X = Active E X₀)
    (hmax : ∀ Y, Best3 E Q N Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card)
    (hr : Can (side E X) Q (left N X) 4 v) (hd : deg (side E X) Q (left N X) v = 5)
    (hv' : Hot E Q N v') (hadj : OAdj E v v') (hv'X : v' ∉ X) : v ∈ X₀ := by
  have t := hX.1.1.1.1
  have hvD := (t.drop hM hr).1
  obtain ⟨hvH, e, he, hv, hs, hoth⟩ := t.high hM hr hd
  by_cases h3 : 3 ≤ e.card
  · by_contra hv0
    have hc : (exceptions E Q N).card < (e.erase v).card := by
      rw [card_erase_of_mem hv]
      have := hM.few
      omega
    obtain ⟨w,hm,hn⟩ := exists_mem_notMem_of_card_lt_card hc
    have hwX := hs hm
    obtain ⟨hwv,hw1⟩ := mem_erase.mp hm
    have heA : e ∈ Active E X₀ := by
      rw [← hAct]
      exact mem_filter.mpr ⟨he, h3, by rw [inter_eq_singleton hv hvD hs, card_singleton]⟩
    obtain ⟨_, _, h1⟩ := mem_filter.mp heA
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hva : v ∈ e ∩ (verts E \ X₀) :=
      mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨(mem_sdiff.mp hvD).1, hv0⟩⟩
    have hw0 : w ∈ X₀ := by
      by_contra hw0
      have hwa : w ∈ e ∩ (verts E \ X₀) :=
        mem_inter.mpr ⟨hw1, mem_sdiff.mpr ⟨subset_verts he hw1, hw0⟩⟩
      rw [ha, mem_singleton] at hva hwa
      exact hwv (hwa.trans hva.symm)
    have hc2 := (hX.1.swap hM hr hvH hs hoth hw1 hwv hn).2
    have hsubA := trade_active t.indep hvD he hv hs hoth hw1 hwv h3
    have hA' := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
    have hc3 : Best3 E Q N (insert v (X.erase w)) :=
      ⟨hc2,fun Y hY => by rw [hA']; exact hX.2 Y hY⟩
    have hle := hmax _ ⟨hc3, hA'.trans hAct⟩
    have hss : insert w ((verts E \ X) ∩ X₀) ⊆ (verts E \ insert v (X.erase w)) ∩ X₀ := by
      intro x hx
      rcases mem_insert.mp hx with hxw | hx
      · rw [hxw]
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨subset_verts he hw1,
          fun h => (mem_insert.mp h).elim hwv fun h' => (mem_erase.mp h').1 rfl⟩, hw0⟩
      · obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx1).1, fun h => ?_⟩, hx2⟩
        rcases mem_insert.mp h with h | h
        · exact hv0 (h ▸ hx2)
        · exact (mem_sdiff.mp hx1).2 (mem_erase.mp h).2
    have hcard := card_le_card hss
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hwX)] at hcard
    omega
  · exfalso
    obtain ⟨w, hw1, hwv⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_, pick_spec (hM.wf e he) hv⟩
    have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw1⟩)
    have h2 := hM.wf e he
    have hecard : (e.erase v).card = 1 := by
      rw [card_erase_of_mem hv]
      omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hecard
    have hwb : w = b := by
      have hwe : w ∈ e.erase v := mem_erase.mpr ⟨hwv, hw1⟩
      rw [hb] at hwe
      exact mem_singleton.mp hwe
    have hee : ({v, w} : Finset V) = e := by
      rw [hwb, ← hb, insert_erase hv]
    have hwH := hX.1.tail hM hr hvH hs hoth hw1 hwv
    have hadj2 : OAdj E v w := ⟨hwv.symm, by rw [hee]; exact he⟩
    have hww := hM.matching v w v' hvH.1 hvH.2 hwH.1 hwH.2 hv'.1 hv'.2 hadj2 hadj
    exact hv'X (hww ▸ hwX)

end Moon.InnerProof

end

/-! ## MoonInner.Select -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

/-- Four-colour input with every row retained. -/
structure Four (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop where
  rows : Rows Q N
  size : 7 ≤ Q.card
  wf : WF E
  fail : ¬ Sol E Q N 4
  exists_can : ∃ v, Can E Q N 4 v
  degree : ∀ v, Can E Q N 4 v → deg E Q N v ≤ 5
  indep : ∀ u v, Can E Q N 4 u → Can E Q N 4 v → deg E Q N u = 5 →
    deg E Q N v = 5 → OAdj E u v → False
  low : ∀ v, Can E Q N 4 v → v ∈ Q.biUnion N → deg E Q N v ≤ 4

structure Selected (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (X : Finset V) : Prop where
  choice : Choice E Q N X
  four : Four (side E X) Q (left N X)
  tails : ∀ v, Can (side E X) Q (left N X) 4 v → deg (side E X) Q (left N X) v = 5 →
    Hot E Q N v ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧ ∀ w ∈ e, w ≠ v → Hot E Q N w

theorem select [Fintype V] (hM : Input E Q N) : ∃ X, Selected E Q N X := by
  obtain ⟨X₀, hX₀⟩ := optimum hM
  obtain ⟨X, ⟨hX, hAct⟩, hmax⟩ :=
    exists_max_of (P := fun X => Best3 E Q N X ∧ Active E X = Active E X₀)
      (fun X => ((verts E \ X) ∩ X₀).card) univ (fun _ _ => subset_univ _) ⟨X₀, hX₀, rfl⟩
  have hmax' : ∀ Y, Best3 E Q N Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card := hmax
  have t := hX.1.1.1.1
  have hhigh : ∀ v, Can (side E X) Q (left N X) 4 v →
      deg (side E X) Q (left N X) v = 5 → Hot E Q N v :=
    fun _ hr hd => (t.high hM hr hd).1
  have hdeg' : ∀ v, Can (side E X) Q (left N X) 4 v → deg (side E X) Q (left N X) v ≤ 5 := by
    intro v hr
    have h1 := (t.drop hM hr).2.2
    have h2 := hM.degree v (t.lift hM.toBound hr)
    omega
  refine ⟨X,t,⟨?_,hM.size,hM.wf.mono (inside_subset _ _),t.fail hM.toBound,t.ex,hdeg',?_,?_⟩,?_⟩
  · exact ⟨fun i hi => (card_le_card sdiff_subset).trans (hM.rows.size i hi),
      fun i hi j hj x hx hy => hM.rows.sep _ hi _ hj x (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1⟩
  · intro u v hu hv hdu hdv hadj
    have hpair := mem_inside.mp hadj.2
    have huD : u ∈ verts E \ X := hpair.2 (mem_insert_self _ _)
    have hvD : v ∈ verts E \ X := hpair.2 (mem_insert_of_mem (mem_singleton_self _))
    have hadjE : OAdj E u v := ⟨hadj.1, hpair.1⟩
    have hu0 := hX.key hM hAct hmax' hu hdu (hhigh v hv hdv) hadjE (mem_sdiff.mp hvD).2
    have hv0 := hX.key hM hAct hmax' hv hdv (hhigh u hu hdu) hadjE.symm (mem_sdiff.mp huD).2
    refine hX₀.1.1.1.1.indep _ hpair.1 fun x hx => ?_
    rcases mem_insert.mp hx with hxu | hx
    · rw [hxu]
      exact hu0
    · rw [mem_singleton.mp hx]
      exact hv0
  · intro v hr hm
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hm
    have h5 := hdeg' v hr
    by_contra hn
    exact hX.1.1.clean hM hr (by omega) (mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp hx).1⟩)
  · intro v hr hd
    obtain ⟨h6, e, he, hv, hs, hoth⟩ := t.high hM hr hd
    exact ⟨h6, e, he, hv, hs,fun _ hw hwv => hX.1.tail hM hr h6 hs hoth hw hwv⟩

theorem Selected.clear (t : Selected E Q N X) (hM : Input E Q N)
    (hr : Can (side E X) Q (left N X) 4 v) (hd : 4 ≤ hdeg (side E X) v) :
    v ∉ Q.biUnion N := by
  have hn := (mem_sdiff.mp (t.choice.drop hM hr).1).2
  intro hm
  have hm' : v ∈ Q.biUnion (left N X) := by simpa [left,hn] using hm
  have h := t.four.low _ hr hm'
  rw [deg,ite_eq_left hm'] at h
  omega

end Moon.InnerProof

end

/-! ## MoonInner.Degree -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

variable {k : ℕ} {c : V → ℕ} {M : V → Finset V}

def Fit (Q : Finset V) (N : V → Finset V) (k : ℕ) (c : V → ℕ) : Prop :=
  ∃ f : Fin k ↪ V, (∀ a, f a ∈ Q) ∧ ∀ a, ∀ v ∈ N (f a), c v ≠ a.val

theorem Fit.change (h : Fit Q N k c) {d : V → ℕ}
    (hsub : ∀ i ∈ Q, M i ⊆ N i) (he : ∀ x ∈ Q.biUnion M, d x = c x) : Fit Q M k d := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun a x hx => by rw [he x (mem_biUnion.mpr ⟨_,hf a,hx⟩)]; exact h a x (hsub _ (hf a) hx)⟩

theorem Fit.drop (h : Fit Q N k c) (v : V) : Fit Q (Drop N v) k c :=
  h.change (fun _ _ => erase_subset _ _) (fun _ _ => rfl)

theorem Fit.restore (h : Fit Q (Drop N v) k c) (hn : v ∉ Q.biUnion N) : Fit Q N k c :=
  h.change (fun _i hi _x hx => mem_erase.mpr
    ⟨fun he => hn (mem_biUnion.mpr ⟨_,hi,he ▸ hx⟩),hx⟩) (fun _ _ => rfl)

def ban (N : V → Finset V) (f : Fin k ↪ V) (x : V) : Finset ℕ :=
  (univ.filter fun a => x ∈ N (f a)).image Fin.val

theorem ban_bound (hr : Rows Q N) {f : Fin k ↪ V} (hf : ∀ i, f i ∈ Q) (x : V) :
    (ban N f x).card ≤ if x ∈ Q.biUnion N then 1 else 0 := by
  refine card_image_le.trans ?_
  split
  · exact card_le_one.mpr fun i hi j hj => f.injective
      (hr.sep _ (hf i) _ (hf j) x (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  · rename_i hn
    rw [Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun i hi => hn (mem_biUnion.mpr ⟨_,hf i,(mem_filter.mp hi).2⟩)

theorem patched {D : Finset (Finset V)} (ds : D ⊆ E)
    (hc : ∀ x, c x < k) (he : ∀ e ∈ del E v, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    {f : Fin k ↪ V} (hf : ∀ i, f i ∈ Q)
    (hp : ∀ i, ∀ x ∈ Drop N v (f i), c x ≠ i.val)
    (ms : ∀ i, M i ⊆ N i) {a : ℕ} (ha : a < k)
    (hban : a ∉ ban N f v)
    (hfree : ∀ e ∈ D, v ∈ e → ∃ w ∈ e, w ≠ v ∧ c w ≠ a) :
    Sol D Q M k := by
  refine ⟨Function.update c v a,?_,?_,f,hf,?_⟩
  · intro x
    by_cases h : x = v
    · simpa [h]
    rw [Function.update_of_ne h]
    exact hc x
  · intro e hd
    by_cases hv : v ∈ e
    · obtain ⟨x,hx,hn,hn'⟩ := hfree e hd hv
      exact ⟨x,hx,v,hv,by simpa [Function.update_of_ne hn] using hn'⟩
    obtain ⟨x,hx,y,hy,hne⟩ := he e (mem_del.mpr ⟨ds hd,hv⟩)
    refine ⟨x,hx,y,hy,?_⟩
    rw [Function.update_of_ne (fun h : x = v => hv (h ▸ hx)),
        Function.update_of_ne (fun h : y = v => hv (h ▸ hy))]
    exact hne
  · intro i x hx
    by_cases h : x = v
    · subst x
      rw [Function.update_self]
      exact fun e => hban (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ms _ hx⟩,e.symm⟩)
    rw [Function.update_of_ne h]
    exact hp i _ (mem_erase.mpr ⟨h,ms _ hx⟩)

theorem supply {D : Finset (Finset V)} (hwf : WF E) (hr : Rows Q N)
    (ds : D ⊆ E) (can : Can E Q N k v) (ms : ∀ i, M i ⊆ N i)
    (hdeg' : hdeg D v + (if v ∈ Q.biUnion N then 1 else 0) < k) :
    Sol D Q M k := by
  obtain ⟨c,hc,he,f,hf,hp⟩ := can
  have hsize : (((D.filter fun e => v ∈ e).image fun e => c (pick v e)) ∪
      ban N f v).card < (range k).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (ban_bound hr hf v))) hdeg'
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hsize
  refine patched ds hc he hf hp ms (mem_range.mp ha) (fun h => hn (mem_union_right _ h)) ?_
  intro e hd hv
  obtain ⟨hx,hx'⟩ := pick_spec (hwf e (ds hd)) hv
  exact ⟨_,hx,hx',fun h => hn (mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨hd,hv⟩,h⟩))⟩

theorem lower (hwf : WF E) (hr : Rows Q N) (hfail : ¬ Sol E Q N k)
    (can : Can E Q N k v) : k ≤ deg E Q N v :=
  le_of_not_gt fun lt => hfail (supply hwf hr (Subset.refl E) can (fun _ => Subset.rfl) lt)

theorem propagate (hwf : WF E) (hr : Rows Q N) (can : Can E Q N k v)
    (hd : deg E Q N v ≤ k) {e : Finset V} (he : e ∈ E) (hv : v ∈ e) (hw : w ∈ e) :
    Can E Q N k w := by
  refine supply hwf hr (filter_subset _ _) can (fun _ => erase_subset _ _) ?_
  have h := hdeg_succ_le (show del E w ⊆ E from filter_subset _ _) he
    (fun he' => (mem_del.mp he').2 hw) hv
  unfold deg at hd
  omega

theorem base_le (v : V) (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) :
    hdeg E v ≤ deg E Q N v := Nat.le_add_right _ _

theorem unpinned (hn : v ∉ Q.biUnion N) : deg E Q N v = hdeg E v := by simp [deg, hn]

theorem outside (_h : ¬ Sol E Q N k) (can : Can E Q N k v) (D : Finset (Finset V))
    (hd : ∀ e ∈ D, e ∈ E ∧ v ∉ e) (hn : v ∉ Q.biUnion N) :
    Sol D Q N k := by
  obtain ⟨c,hc,he,hf⟩ := can
  exact ⟨c,hc,fun e he' => he _ (mem_del.mpr (hd e he')),Fit.restore hf hn⟩

end Moon.InnerProof

end

/-! ## MoonInner.Clique -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

variable {k : ℕ} {W : Finset V}

/-- In a critical clique at least k-1 mates can take the vacancy. -/
theorem movable_clique (wf : WF E) (rows : Rows Q N)
    (sz : W.card = k+1) (cl : OClique E W)
    (vc : Can E Q N k v) (hv : v ∈ W) (vd : deg E Q N v ≤ k+1) :
    ∃ T ⊆ W, k ≤ T.card+1 ∧ ∀ x ∈ T, Can E Q N k x := by
  obtain ⟨c,hc,he,f,hf,hp⟩ := vc
  let B := ((qrest E W v).image fun e => c (pick v e)) ∪ ban N f v
  have hB : B.card ≤ 1 := by
    have hr := qrest_card cl hv
    refine ((card_union_le _ _).trans (Nat.add_le_add card_image_le (ban_bound rows hf v))).trans ?_
    unfold deg at vd
    omega
  have inj : ∀ x ∈ W.erase v, ∀ y ∈ W.erase v, c x = c y → x = y := by
    intro x hx y hy heq
    obtain ⟨nx,hx⟩ := mem_erase.mp hx
    obtain ⟨ny,hy⟩ := mem_erase.mp hy
    by_contra hne
    exact pair_col he (cl x hx y hy hne) nx ny heq
  have few : ((W.erase v).filter fun x => c x ∈ B).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact inj x hx y hy (card_le_one.mp hB _ hx' _ hy')
  refine ⟨(W.erase v).filter fun x => c x ∉ B,(filter_subset _ _).trans (erase_subset _ _),?_,?_⟩
  · have := card_filter_add_card_filter_not (s := W.erase v) fun x => c x ∈ B
    rw [card_erase_of_mem hv] at this
    omega
  intro x hx
  obtain ⟨hx,nb⟩ := mem_filter.mp hx
  refine patched (filter_subset _ _) hc he hf hp (fun _ => erase_subset _ _) (hc x)
    (fun h => nb (mem_union_right _ h)) ?_
  intro e he' hv'
  obtain ⟨hd,hn⟩ := mem_del.mp he'
  rcases qrest_or (Q := W) hd hv' with hm|⟨y,hy,hn',rfl⟩
  · obtain ⟨hw,nw⟩ := pick_spec (wf e hd) hv'
    exact ⟨_,hw,nw,fun e' => nb (mem_union_left _ (mem_image.mpr ⟨e,hm,e'⟩))⟩
  · exact ⟨y,by simp,hn',fun h => hn (mem_insert_of_mem (mem_singleton.mpr
      (inj _ hx _ (mem_erase.mpr ⟨hn',hy⟩) h.symm)))⟩

theorem fill_clique (wf : WF E) (rows : Rows Q N)
    (sz : W.card = k+1) (cl : OClique E W) (hk : 4 ≤ k)
    (bound : ∀ x, Can E Q N k x → deg E Q N x ≤ k+1)
    (matchH : ∀ a b d, Can E Q N k a → deg E Q N a = k+1 →
      Can E Q N k b → deg E Q N b = k+1 → Can E Q N k d → deg E Q N d = k+1 →
      OAdj E a b → OAdj E a d → b = d)
    (vc : Can E Q N k v) (hv : v ∈ W) : ∀ x ∈ W, Can E Q N k x := by
  obtain ⟨T,hs,ht,hc⟩ := movable_clique wf rows sz cl vc hv (bound v vc)
  have hlo : ∃ a ∈ T, deg E Q N a ≤ k := by
    by_contra! hn
    have hh : ∀ a ∈ T, deg E Q N a = k+1 :=
      fun a ha => le_antisymm (bound a (hc a ha)) (hn a ha)
    obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (show 2 < T.card by omega)
    exact bd (matchH a b d (hc _ ha) (hh _ ha) (hc _ hb) (hh _ hb) (hc _ hd) (hh _ hd)
      ⟨ab,cl a (hs ha) b (hs hb) ab⟩ ⟨ad,cl a (hs ha) d (hs hd) ad⟩)
  obtain ⟨a,ha,da⟩ := hlo
  intro x hx
  by_cases h : a = x
  · exact h ▸ hc a ha
  exact propagate wf rows (hc a ha) da (cl _ (hs ha) _ hx h) (by simp) (by simp)

theorem Four.clique (h : Four E Q N) (sz : W.card = 5) (cl : OClique E W) :
    ∀ x ∈ W, Can E Q N 4 x ∧ x ∉ Q.biUnion N := by
  obtain ⟨v,hv⟩ := h.exists_can
  have vm : v ∈ W := by
    obtain ⟨c,hc,he,_⟩ := hv
    exact hole_mem_clique hc he sz cl
  have all := fill_clique h.wf h.rows sz cl (k := 4) le_rfl h.degree
    (fun a b _ ac ad bc bd _ _ ab _ => (h.indep a b ac bc ad bd ab).elim) hv vm
  intro x hx
  refine ⟨all _ hx, fun hm => ?_⟩
  have := h.low _ (all _ hx) hm
  rw [deg,ite_eq_left hm] at this
  have := qrest_card cl hx
  omega

def Clear (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (u : V) :=
  Can E Q N 5 u ∧ u ∉ Q.biUnion N

theorem Selected.clique (t : Selected E Q N X) (h : Input E Q N)
    (hw : HasK5 (side E X)) :
    ∃ W : Finset V, W.card = 5 ∧ OClique E W ∧ ∀ x ∈ W, Clear E Q N x := by
  obtain ⟨W,sz,cl⟩ := hw
  refine ⟨W,sz,fun _ ha _ hb ne => (mem_inside.mp (cl _ ha _ hb ne)).1,?_⟩
  intro x hx
  have hc := (t.four.clique sz cl x hx).1
  refine ⟨t.choice.lift h.toBound hc,t.clear h hc ?_⟩
  have := qrest_card cl hx
  omega

theorem clean_degree (h : Input E Q N) (hc : Clear E Q N v) :
    5 ≤ hdeg E v ∧ hdeg E v ≤ 6 := by
  rw [← unpinned hc.2]
  exact ⟨lower h.wf h.rows h.fail hc.1,h.degree _ hc.1⟩

end Moon.InnerProof

end

/-! ## MoonInner.Suppliers -/

section
/- Adapted from Hyper.CliqueSetup and Hyper.Tails. The matching is
   transported unchanged outside the clique, even for a deletion. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)}

theorem rem_deg (hM : Input E R N) {u : V} (hr : Clear E R N u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  obtain ⟨h1,h2⟩ := clean_degree hM hr
  omega

theorem Clear.hot {x : V} (hx : Clear E R N x) (hd : hdeg E x = 6) :
    Hot E R N x := ⟨hx.1,(unpinned hx.2).trans hd⟩

/-- A clique of removable vertices has at most two vertices of degree six. -/
theorem clique_high_le (hM : Input E R N) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) : (Q.filter fun u => hdeg E u = 6).card ≤ 2 := by
  by_contra h
  have h' : 2 < (Q.filter fun u => hdeg E u = 6).card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h'
  simp only [mem_filter] at ha hb hc
  have A := (hQr a ha.1).hot ha.2
  have B := (hQr b hb.1).hot hb.2
  have C := (hQr c hc.1).hot hc.2
  exact hbc (hM.matching a b c A.1 A.2 B.1 B.2 C.1 C.2
    ⟨hab, hQ a ha.1 b hb.1 hab⟩ ⟨hac, hQ a ha.1 c hc.1 hac⟩)

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : Input E R N) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := clique_high_le hM hQ hQr
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := clique_high_le hM hQ hQr
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

theorem blockedAt_card (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    (blockedAt E₁ Q c u).card + 4 ≤ hdeg E u := by
  have hsub : blockedAt E₁ Q c u ⊆
      ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
    intro d hd
    obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
    obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
  have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E Q u := by
    intro e he
    obtain ⟨he, heQ⟩ := mem_filter.mp he
    exact mem_qrest_of_inter (h₁ he) heQ
  have h1 := card_le_card hsub
  have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
      ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
  have h3 := card_le_card hsub2
  have h4 := qrest_card hQ hu
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    {M : V → Finset V} (hm : ∀ i ∈ R, M i ⊆ N i) (hfit : Fit R M 5 c)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    Sol E₁ R M 5 := by
  -- the lists: the colours not blocked
  have hLc : ∀ u ∈ Q, 9 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    intro u hu
    have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd =>
      mem_range.mpr (mem_blockedAt.mp hd).1
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_range] at h1
    have h2 := blockedAt_card hM hQc hQ h₁ c hu
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 3
        · have := hone u hu
          have := hLc u (hK hu)
          have := (clean_degree hM (hQr u (hK hu))).2
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := hLc w (hK hw)
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_,?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs
  · refine hfit.change (fun _ _ => Subset.rfl) ?_
    intro x hx
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hx
    have hxQ : x ∉ Q := fun h => (hQr x h).2 (mem_biUnion.mpr ⟨i,hi,hm i hi hn⟩)
    exact ite_eq_right hxQ

theorem clique_blocked (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hfit : Fit R N 5 c) (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.fail (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 (fun _ _ => Subset.rfl) hfit hno)

theorem clique_exists_col (_hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Clear E R N u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ Fit R N 5 c ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2, hf⟩ := (hQr u hu).1
  exact ⟨c, hc1, Fit.restore hf (hQr _ hu).2, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

/-! ### The other edges at a clique vertex -/

/-- A vertex of `Q` of degree five lies in exactly one edge that is not a pair inside `Q`; that
edge meets `Q` only there. -/
theorem clique_low_edge (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hf, hc2⟩ := clique_exists_col hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blocked hM hQc hQ hQr hc1 hf hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h

/-- A vertex of `Q` of degree six lies in exactly two edges that are not pairs inside `Q`. -/
theorem clique_high_edges (_hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (_hQr : ∀ u ∈ Q, Clear E R N u) {u : V} (hu : u ∈ Q) (hhigh : hdeg E u = 6) :
    ∃ e₁ e₂, e₁ ∈ E ∧ e₂ ∈ E ∧ e₁ ≠ e₂ ∧ u ∈ e₁ ∧ u ∈ e₂ ∧
      (∀ u' ∈ Q, u' ≠ u → e₁ ≠ {u, u'} ∧ e₂ ≠ {u, u'}) ∧
      ∀ g ∈ E, u ∈ g → g = e₁ ∨ g = e₂ ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h2 : (qrest E Q u).card = 2 := by omega
  obtain ⟨e₁, e₂, hne, he⟩ := card_eq_two.mp h2
  have h1m : e₁ ∈ qrest E Q u := by
    rw [he]
    exact mem_insert_self _ _
  have h2m : e₂ ∈ qrest E Q u := by
    rw [he]
    exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨h1E, h1u, h1p⟩ := mem_qrest.mp h1m
  obtain ⟨h2E, h2u, h2p⟩ := mem_qrest.mp h2m
  refine ⟨e₁, e₂, h1E, h2E, hne, h1u, h2u,
    fun u' hu' hne' => ⟨h1p u' hu' hne', h2p u' hu' hne'⟩, fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_insert, mem_singleton] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem tails_rem (hM : Input E R N) {Q : Finset V} (hQr : ∀ u ∈ Q, Clear E R N u) {s : V}
    (hs : s ∈ tails E Q) : Can E R N 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact propagate hM.wf hM.rows (hQr _ hu).1 (by rw [unpinned (hQr _ hu).2,h5])
    he (mem_of_inter_eq hQ) hse

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : Input E R N) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Clear E R N u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hfit : Fit R N 5 c) (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hfit hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end Moon.InnerProof

end
