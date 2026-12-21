import HighSeven.Optimization
import HighSeven.OreReduction

/-! ## Selection -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P L : Finset (Finset V)} {C X A B T : Finset V}
  {w r x y p q t e : V} {F : Finset V → Prop} {rate : Finset (Finset V) → ℕ}

theorem Wide.move (s : Wide P w C X x A B)
    (d : Directed (dropX P X) w (cut P X C) x (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)))
    (l : Legal (dropX P X) w (cut P X C) y
      (((insert x A).erase y) ∩ verts (dropX P X)) (B ∩ verts (dropX P X)))
    (m : y ∈ insert x A) (rc : r ∈ cut P X C) :
    Wide P w C X y ((insert x A).erase y) B := by
  have xb : x ∉ B := fun v => (mem_erase.mp (s.flip.left v)).1 rfl
  have ext : insert x A ∪ B = verts P \ X := by
    rw [insert_union,s.cover,insert_erase (verts_sub s.live)]
  have dis := disjoint_insert_left.mpr ⟨xb,s.dis⟩
  have yb := disjoint_left.mp dis m
  have u : (insert x A).erase y ⊆ verts P \ X := by
    rw [← ext]; exact (erase_subset ..).trans subset_union_left
  refine ⟨l.1.1,by rw [← ext,erase_union_distrib,erase_eq_of_notMem yb],dis.mono_left
    (erase_subset ..),?_,s.cb,?_⟩
  · rw [← trim u]; exact l.1.2.2.2.1
  · rw [insert_erase m]
    rcases d.2 with h|h
    · have rb := (mem_inter.mp (h.2 rc)).1
      have cp := s.pin.resolve_right (fun k => disjoint_left.mp dis
        (k.2 (mem_inter.mpr ⟨(mem_inter.mp rc).1,(mem_sdiff.mp (verts_sub (mem_inter.mp rc).2)).1⟩)) rb)
      have xn : x ∉ C := fun m' =>
        xb (mem_inter.mp (h.2 (mem_inter.mpr ⟨m',s.live⟩))).1
      exact .inl ⟨cp.1,fun i a => mem_insert_of_mem ((mem_insert.mp (cp.2 a)).resolve_left
        (fun eq => xn (eq ▸ (mem_inter.mp a).1)))⟩
    have wb := (mem_inter.mp h.1).1
    have cp := s.pin.resolve_left (fun k => disjoint_left.mp dis k.1 wb)
    exact .inr ⟨mem_insert_of_mem wb,cp.2⟩

/-- Inputs before minimizing the two side costs. For each singleton
palette the possible holes are taken across *all* its legal splits. -/
def Prepared (P : Finset (Finset V)) (w : V) (C : Finset V) : Prop :=
  ∃ (F : Finset V → Prop) (rate : Finset (Finset V) → ℕ),
    (∃ X, F X) ∧ (∀ X, F X → Palette P w C X) ∧
    ∀ X, F X → let E := dropX P X
               let D := cut P X C
               ∀ p q, Possible E w D p → Possible E w D q → p ≠ q →
               ({p,q} : Finset V) ∈ E →
               Denied E w D (score E rate) p → Denied E w D (score E rate) q →
               p ∉ C ∧ q ∉ C ∧ ∃ t ∈ X, ({t,p} : Finset V) ∈ P ∧ ({t,q} : Finset V) ∈ P ∧
                 Charge P rate p q t ∧ Charge P rate q p t ∧
                 (hdeg E p = 5 → F (swapX X p t)) ∧ (hdeg E q = 5 → F (swapX X q t)) ∧
                 ∀ v, Possible E w D v → ({p,v} : Finset V) ∈ P → ({q,v} : Finset V) ∈ P →
                   ({t,v} : Finset V) ∉ P

theorem Prepared.output (a : Prepared P w C) (e : Exterior P w r C) :
    ∃ X, Palette P w C X ∧ Output (dropX P X) w r (cut P X C) := by
  obtain ⟨Fam,bill,ne,pal,adj⟩ := a
  obtain ⟨X,z⟩ := winner e ne pal bill
  have px := pal _ z.chosen
  let E := dropX P X
  let D := cut P X C
  have data := px.data e
  refine ⟨X,px,restricted (fee := score E bill) data ?_⟩
  intro x A B best p pm q qm pq edge
  by_contra denied
  obtain ⟨pd,qd⟩ := not_or.mp denied
  have poss (i) (m : i ∈ smark E x A) : Possible E w D i :=
    ⟨_,_,(best.move data m).1.1.legal⟩
  obtain ⟨pc,qc,t,tx,tp,tq,bp,bq,gp,gq,no⟩ :=
    adj X z.chosen p q (poss p pm) (poss q qm) pq edge pd qd
  obtain ⟨J,K,s,rfl,rfl⟩ := px.expand best.1.1.legal
  have eq := s.trim_add
  have mk : smark E x (J ∩ verts E) = smark P x J := by unfold smark; rw [eq]
  have ta : Tight P x J := by
    obtain ⟨wf,fail,small,hole⟩ := best.tight data
    unfold smark at hole
    rw [eq] at wf fail small hole
    exact ⟨wf,fail,small,hole⟩
  have tx' : t ∉ insert x J := by
    intro m
    rcases mem_insert.mp m with rfl|m
    · exact outside s.live tx
    exact (mem_sdiff.mp (mem_erase.mp (s.left m)).2).2 tx
  have trade (i j) (im : i ∈ smark E x (J ∩ verts E)) (jm : j ∈ smark E x (J ∩ verts E))
      (ic : i ∉ C) (iw : i ≠ w) (ji : j ≠ i) (tj : ({t,j} : Finset V) ∈ P)
      (charge : Charge P bill i j t) (go : hdeg E i = 5 → Fam (swapX X i t)) :
      Tight P t ((insert x J).erase i) := by
    have h := best.move data im
    have eq' : ((insert x J).erase i) ∩ verts E = (insert x (J ∩ verts E)).erase i := by
      rw [erase_inter,insert_inter_of_mem s.live]
    rw [← eq'] at h
    have rc : r ∈ cut P X C := mem_inter.mpr ⟨e.rc,
      mem_verts.mpr ⟨_,data.wr,by simp⟩⟩
    have side := s.move best.1.1 h.1.1.legal (smark_subset (mk ▸ im)) rc
    exact side.traded e z pal h ic iw (mem_erase.mpr ⟨ji,smark_subset (mk ▸ jm)⟩) tx tj charge go
  obtain ⟨v,vm,pv,qv,tv⟩ := pair_close ta (mk ▸ pm) (mk ▸ qm) pq tx' (drop_sub edge) tp tq
    (trade p q pm qm pc (fun h => pd (Or.inr h)) pq.symm tq bp gp)
    (trade q p qm pm qc (fun h => qd (Or.inr h)) pq tp bq gq)
  exact no v (poss v (mk.symm ▸ vm)) pv qv tv
end BK9.F.Walk

end

/-! ## Cut -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P L M : Finset (Finset V)}
  {T C X : Finset V} {w r x e p q t : V}

/-- Count the pairs whose two positions are both present. -/
def count (M G : Finset (Finset V)) := (M ∩ G).card

def Triangle (M : Finset (Finset V)) (p q t : V) : Prop :=
  ({p,q} : Finset V) ∈ M ∧ ∀ g ∈ M, p ∈ g → g = {p,q} ∨ g = {p,t}

theorem add_count (m : M ⊆ P) (a : Triangle M p q t) (S : Finset V) (np : p ∉ S) (nt : t ∉ S)
    (pq : p ≠ q) (pt : p ≠ t) :
    score P (count M) (insert p S) = score P (count M) S + if q ∈ S then 1 else 0 := by
  let Z := M ∩ inside P S
  have eq : M ∩ inside P (insert p S) = if q ∈ S then insert {p,q} Z else Z := by
    ext g
    have easy (h : g ∈ Z) : g ∈ M ∩ inside P (insert p S) :=
      mem_inter.mpr ⟨(mem_inter.mp h).1,mem_inside.mpr
        ⟨m (mem_inter.mp h).1,(mem_inside.mp (mem_inter.mp h).2).2.trans (subset_insert ..)⟩⟩
    constructor
    · intro h
      obtain ⟨mg,ig⟩ := mem_inter.mp h
      have sub := (mem_inside.mp ig).2
      by_cases gp : p ∈ g
      · rcases a.2 g mg gp with rfl|rfl
        · have qs := (mem_insert.mp (sub (by simp : q ∈ ({p,q} : Finset V)))).resolve_left pq.symm
          simp [qs]
        exact (nt ((mem_insert.mp (sub (by simp : t ∈ ({p,t} : Finset V)))).resolve_left pt.symm)).elim
      have gz : g ∈ Z := mem_inter.mpr ⟨mg,mem_inside.mpr ⟨m mg,fun i h =>
        (mem_insert.mp (sub h)).resolve_left (fun eq => gp (eq ▸ h))⟩⟩
      split <;> simp [gz]
    intro h
    split at h
    · rename_i qs
      rcases mem_insert.mp h with rfl|h
      · exact mem_inter.mpr ⟨a.1,mem_inside.mpr ⟨m a.1,pair_subset_of_mem
          (mem_insert_self ..) (mem_insert_of_mem qs)⟩⟩
      exact easy h
    exact easy h
  have new : ({p,q} : Finset V) ∉ Z :=
    fun h => np ((mem_inside.mp (mem_inter.mp h).2).2 (mem_insert_self ..))
  unfold score count
  rw [eq]
  split
  · exact card_insert_of_notMem new
  · exact rfl

theorem denied (P M : Finset (Finset V))
    (d : Denied P w C (score P (count M)) p) :
    p ≠ w ∧ (p ∈ C ∨ 4 < hdeg P p ∨ p ∈ verts M) := by
  have pw := (not_or.mp d).2
  refine ⟨pw,?_⟩
  by_contra! h
  apply d
  left
  refine ⟨pw,h.1,h.2.1,?_⟩
  intro S _
  unfold score count
  congr 1
  ext g
  simp only [mem_inter,mem_inside]
  constructor
  · rintro ⟨mg,i,sub⟩
    exact ⟨mg,i,fun v hv => (mem_insert.mp (sub hv)).resolve_left
      (fun eq => h.2.2 (mem_verts.mpr ⟨g,mg,eq ▸ hv⟩))⟩
  exact fun a => ⟨a.1,a.2.1,a.2.2.trans (subset_insert ..)⟩
end BK9.F.Walk

end

/-! ## Pattern -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {C T : Finset V}
  {e x r w : V}

/-- Priorities on the singleton class, BEFORE either two-side minimum.
M consists of all pairs of the counted high triangles, including
the two pairs to the position currently in X. -/
def Control (L : Finset (Finset V)) (T C : Finset V) (w : V) : Prop :=
  let P := dropX L T
  ∃ (F : Finset V → Prop) (M : Finset (Finset V)), (∃ X, F X) ∧ M ⊆ P ∧
    (∀ i ∈ verts M, hdeg L i = 6) ∧
    (∀ X, F X → Palette P w C X) ∧
    ∀ X, F X → let E := dropX P X
               let D := cut P X C
               ∀ p q, Possible E w D p → Possible E w D q → p ≠ q → ({p,q} : Finset V) ∈ E →
                 hdeg L p = 6 → hdeg L q = 6 →
                 (p ∉ verts M → q ∉ verts M → hdeg E p = 5 → hdeg E q ≠ 5) ∧
                 (p ∈ verts M ∨ q ∈ verts M → ∃ t ∈ X,
                   Triangle M p q t ∧ Triangle M q p t ∧ Triangle M t p q ∧ Triangle M t q p ∧
                   (hdeg E p = 5 → F (swapX X p t)) ∧ (hdeg E q = 5 → F (swapX X q t)) ∧
                   ∀ v, Shaded (del P v) C → ({p,v} : Finset V) ∈ P → ({q,v} : Finset V) ∈ P →
                     ({t,v} : Finset V) ∉ P)

theorem Pattern.prepared (a : Pattern L T C e x r) (d : Exterior (dropX L T) w r C)
    (con : Control L T C w) : Prepared (dropX L T) w C := by
  obtain ⟨Fam,M,ex,sub,high,pal,adj⟩ := con
  refine ⟨Fam,count M,ex,pal,?_⟩
  intro X f
  dsimp only
  let P := dropX L T
  let E := dropX P X
  let D := cut P X C
  have b := pal X f
  have g := b.data d
  intro p q hp hq pq edge pd qd
  have info (i) (u : Possible E w D i) (no : Denied E w D (score E (count M)) i) :
      i = r ∨ (i ∉ C ∧ hdeg L i = 6 ∧ (i ∈ verts M ∨ hdeg E i = 5)) := by
    have si := b.shaded u
    by_cases ic : i ∈ C
    · exact .inl (d.forbid i si ic)
    right
    refine ⟨ic,?_⟩
    rcases (denied E M no).2 with i'|i'|i'
    · exact (ic (mem_inter.mp i').1).elim
    · have bound : hdeg E i ≤ 5 := g.cap _ u
      have deg : hdeg E i < hdeg L i := (b.loss d u ic).trans_le (hdeg_mono drop_sub i)
      have cap := a.cap _ (a.pins.lift si)
      exact ⟨by omega,Or.inr (by omega)⟩
    exact ⟨high i i',.inl i'⟩
  have pi := info p hp pd
  have qi := info q hq qd
  rcases pi with rfl|⟨pc,pl,mp⟩
  · have q6 := (qi.resolve_left pq.symm).2.1
    have := a.low q (drop_sub (by rw [pair_comm]; exact edge)) (a.pins.lift (b.shaded hq))
    omega
  rcases qi with rfl|⟨qc,ql,mq⟩
  · have := a.low p (drop_sub edge) (a.pins.lift (b.shaded hp))
    omega
  obtain ⟨ind,tri⟩ := adj X f p q hp hq pq edge pl ql
  have marked : p ∈ verts M ∨ q ∈ verts M := by
    by_contra! n
    exact ind n.1 n.2 (mp.resolve_left n.1) (mq.resolve_left n.2)
  obtain ⟨t,tx,p1,q1,tp,tq,gp,gq,n⟩ := tri marked
  have pt : p ≠ t := fun h => outside (mem_verts.mpr ⟨_,edge,mem_insert_self ..⟩) (h.symm ▸ tx)
  have qt : q ≠ t := fun h => outside (mem_verts.mpr ⟨_,edge,by simp⟩) (h.symm ▸ tx)
  refine ⟨pc,qc,t,tx,sub tp.1,sub tq.1,?_,?_,gp,gq,fun v u => n v (b.shaded u)⟩
  · exact fun S np nt => ⟨add_count sub p1 S np nt pq pt,add_count sub tq S nt np qt.symm pt.symm⟩
  · exact fun S nq nt => ⟨add_count sub q1 S nq nt pq.symm qt,add_count sub tp S nt nq pt.symm qt.symm⟩

/-- C073 §§1–4 from the pattern and the pre-cost singleton selection.
In particular there is no assumed step rule, mark property or return. -/
theorem Pattern.walk (a : Pattern L T C e x r)
    (select : ∀ w, Exterior (dropX L T) w r C → (∃ X, Palette (dropX L T) w C X) →
      Control L T C w) :
    Ordinary L (insert r (T.erase e)) := by
  obtain ⟨w,d,ex⟩ := a.prepare
  obtain ⟨X,p,out⟩ := (a.prepared d (select w d ex)).output d
  exact a.lift d p rfl out
end BK9.F.Walk

end

/-! ## Binding -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {C X g : Finset V}
  {p t r w : V}

def Hole (P : Finset (Finset V)) (w : V) (C X : Finset V) (p : V) : Prop :=
  Possible (dropX P X) w (cut P X C) p ∧ hdeg (dropX P X) p = 5

structure Bound (P : Finset (Finset V)) (X : Finset V) (p : V) (g : Finset V) : Prop where
  mem : g ∈ P
  src : p ∈ g
  free : p ∉ X
  all : g.erase p ⊆ X
  only : ∀ z ∈ P, p ∈ z → z ≠ g → z ⊆ verts P \ X

theorem Hole.info (h : Hole P w C X p) (b : Palette P w C X) (d : Exterior P w r C) :
    p ∉ C ∧ p ≠ w ∧ hdeg P p = 6 ∧ ∃ g, Bound P X p g := by
  obtain ⟨s,deg⟩ := h
  have sb := b.shaded s
  have xc : p ∉ C := by
    intro m
    have lr := d.dr
    rw [← d.forbid p sb m] at lr
    have := hdeg_mono (drop_sub (P := P) (X := X)) p
    omega
  have hd := b.loss d s xc
  have := d.cap p sb
  have six : hdeg P p = 6 := by omega
  have pw : p ≠ w := fun eq => by rw [eq] at six; have := d.dw; omega
  refine ⟨xc,pw,six,?_⟩
  obtain ⟨A,B,sp,ac⟩ := b.orient s
  have used : ∃ g ∈ P, g ⊆ insert p X := by
    by_contra! none
    have ax : ∀ v ∈ A ∪ B, v ∉ insert p X := by
      rw [sp.2.1]
      intro v hv
      exact fun h => (mem_insert.mp h).elim (mem_erase.mp hv).1 (outside (mem_erase.mp hv).2)
    apply d.fail
    have all : ∀ g ∈ P, Disjoint g (insert p X) → g ∈ del (dropX P X) p := by
      intro g hg dis
      obtain ⟨off,dx⟩ := disjoint_insert_right.mp dis
      exact mem_del.mpr ⟨mem_filter.mpr ⟨hg,dx⟩,off⟩
    refine combine none (disjoint_insert_right.mpr ⟨xc,b.cx⟩) all (A := A) (B := B) ?_
      sp.2.2.1 ac (disjoint_left.mpr fun v m => ax v (mem_union_left _ m))
      (disjoint_left.mpr fun v m => ax v (mem_union_right _ m))
      (sp.2.2.2.1.mono ?_) (sp.2.2.2.2.mono ?_)
    · intro g hg v hv
      rw [sp.2.1]
      exact mem_erase.mpr ⟨fun h => (mem_del.mp hg).2 (h ▸ hv),subset_verts (mem_del.mp hg).1 hv⟩
    all_goals
      intro g hg
      exact mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp hg).1).1,(mem_inside.mp hg).2⟩
  obtain ⟨g,hg,gx⟩ := used
  obtain ⟨u,hu,un⟩ := not_subset.mp (b.allow _ hg)
  have pg : p ∈ g := ((mem_insert.mp (gx hu)).resolve_right un) ▸ hu
  have sub : g.erase p ⊆ X := fun v hv =>
    (mem_insert.mp (gx (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  have px : p ∉ X := outside (hdeg_pos_iff.mp (show 0 < hdeg (dropX P X) p by omega))
  refine ⟨g,hg,pg,px,sub,?_⟩
  have miss : g ∉ dropX P X := by
    obtain ⟨m,n⟩ := pick_spec (d.wf g hg) pg
    exact fun h => disjoint_left.mp (mem_filter.mp h).2 m (sub (mem_erase.mpr ⟨n,m⟩))
  have le : ((dropX P X).filter (fun y => p ∈ y)) ⊆ (P.filter (fun y => p ∈ y)).erase g := by
    intro y m
    obtain ⟨i,j⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨fun e => miss (e ▸ i),mem_filter.mpr ⟨drop_sub i,j⟩⟩
  have eq := eq_of_subset_of_card_le le (by rw [card_erase_of_mem (mem_filter.mpr ⟨hg,pg⟩)]
                                            unfold hdeg at deg six
                                            omega)
  intro z zp pz ne
  have zm : z ∈ (P.filter (fun y => p ∈ y)).erase g := mem_erase.mpr ⟨ne,mem_filter.mpr ⟨zp,pz⟩⟩
  rw [← eq] at zm
  exact (subset_verts (mem_filter.mp zm).1).trans verts_sub

theorem Bound.allow (a : Bound P X p g) (b : Palette P w C X) (d : Exterior P w r C)
    (m : t ∈ g.erase p) : ∀ z ∈ P, ¬ z ⊆ swapX X p t := by
  intro z zp sub
  by_cases pz : p ∈ z
  · have ne : z ≠ g := by
      rintro rfl
      have n := (mem_erase.mp m).1
      have := sub (mem_erase.mp m).2
      simp [swapX,n] at this
    obtain ⟨vk,vn⟩ := pick_spec (d.wf _ zp) pz
    exact (mem_sdiff.mp (a.only _ zp pz ne vk)).2
      (mem_erase.mp ((mem_insert.mp (sub vk)).resolve_left vn)).2
  exact b.allow z zp fun i h =>
    (mem_erase.mp ((mem_insert.mp (sub h)).resolve_left fun e => pz (e ▸ h))).2

theorem Bound.trade (a : Bound P X p g) (b : Palette P w C X) (d : Exterior P w r C)
    (h : Hole P w C X p) (m : t ∈ g.erase p) : Palette P w C (swapX X p t) := by
  obtain ⟨pc,pw,_⟩ := h.info b d
  have tx := a.all m
  let Y := swapX X p t
  have ok := a.allow b d m
  have cy : Disjoint C Y := disjoint_insert_right.mpr ⟨pc,b.cx.mono_right (erase_subset ..)⟩
  have wy : w ∉ Y := fun e =>
    b.wx (mem_erase.mp ((mem_insert.mp e).resolve_left pw.symm)).2
  have wv : w ∈ verts (dropX P Y) := by
    refine mem_verts.mpr ⟨_,mem_filter.mpr ⟨d.wr,?_⟩,mem_insert_self ..⟩
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨wy,disjoint_left.mp cy d.rc⟩
  obtain ⟨A,B,l⟩ := h.1
  obtain ⟨J,K,s,_⟩ := b.expand l
  have cover : J ∪ K = (verts P \ Y).erase t := by
    rw [s.cover]
    ext i
    simp only [Y,swapX,mem_sdiff,mem_erase,mem_insert]
    grind
  have pin (I D) (u : w ∈ insert p I ∧ C ∩ verts P ⊆ insert p D) :
      w ∈ I ∧ C ∩ verts P ⊆ D :=
    ⟨(mem_insert.mp u.1).resolve_left pw.symm,fun i mi =>
      (mem_insert.mp (u.2 mi)).resolve_left (fun e => pc (e ▸ (mem_inter.mp mi).1))⟩
  have pins := s.pin.imp (pin J K) (pin K J)
  have live : t ∈ verts (dropX P Y) := by
    by_contra n
    apply d.fail
    have sub : ∀ z ∈ dropX P Y, z ⊆ J ∪ K := by
      rw [cover]
      exact fun z hz i hi => mem_erase.mpr
        ⟨fun e => n (e ▸ subset_verts hz hi),verts_sub (subset_verts hz hi)⟩
    have part (I D) (u : C ∩ verts P ⊆ D) (e : I ∪ D = J ∪ K)
        (dis : Disjoint I D) (i : HCol (inside P I) 2) (j : HCol (inside P D) 2) :
        Shaded P C := by
      have ff : I ∪ D ⊆ verts P \ Y := by rw [e,cover]; exact erase_subset ..
      refine combine ok cy (fun z hz f => mem_filter.mpr ⟨hz,f⟩) (by rw [e]; exact sub)
        dis (disjoint_left.mpr fun v vi vc => disjoint_left.mp dis vi
          (u (mem_inter.mpr ⟨vc,(mem_sdiff.mp (ff (mem_union_left _ vi))).1⟩)))
        (disjoint_left.mpr fun v vi => (mem_sdiff.mp (ff (mem_union_left _ vi))).2)
        (disjoint_left.mpr fun v vd => (mem_sdiff.mp (ff (mem_union_right _ vd))).2)
        (i.mono ?_) (j.mono ?_)
      all_goals exact fun z hz => mem_inside.mpr ⟨drop_sub (mem_inside.mp hz).1,(mem_inside.mp hz).2⟩
    exact pins.elim (fun u => part J K u.2 rfl s.dis s.ca s.cb)
      (fun u => part K J u.2 (union_comm ..) s.dis.symm s.cb s.ca)
  have next : Wide P w C Y t J K :=
    ⟨live,cover,s.dis,s.ca,s.cb,pins.imp
      (fun u => ⟨mem_insert_of_mem u.1,u.2.trans (subset_insert ..)⟩)
      (fun u => ⟨mem_insert_of_mem u.1,u.2.trans (subset_insert ..)⟩)⟩
  exact ⟨ok,cy,wy,t,_,_,next.legal wv⟩
end BK9.F.Walk

end

/-! ## Activity -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {X Y g z : Finset V}
  {p t i : V}

theorem active_iff : g ∈ Active P X ↔
    g ∈ P ∧ 3 ≤ g.card ∧ ∃ u ∈ g, u ∉ X ∧ g.erase u ⊆ X := by
  rw [Active,mem_filter]
  constructor
  · rintro ⟨gp,n,one⟩
    obtain ⟨u,eq⟩ := card_eq_one.mp one
    have h : u ∈ g ∩ (verts P \ X) := by rw [eq]; simp
    refine ⟨gp,n,u,(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).2,?_⟩
    intro i hi
    obtain ⟨ne,ig⟩ := mem_erase.mp hi
    by_contra ix
    have m : i ∈ g ∩ (verts P \ X) := mem_inter.mpr
      ⟨ig,mem_sdiff.mpr ⟨subset_verts gp ig,ix⟩⟩
    rw [eq] at m
    exact ne (mem_singleton.mp m)
  rintro ⟨gp,n,u,um,ux,sub⟩
  exact ⟨gp,n,by rw [inter_eq_singleton um (mem_sdiff.mpr ⟨subset_verts gp um,ux⟩) sub,card_singleton]⟩

theorem Bound.old (a : Bound P X p g) (h : 3 ≤ g.card) : g ∈ Active P X :=
  active_iff.mpr ⟨a.mem,h,p,a.src,a.free,a.all⟩

theorem Bound.avoid (a : Bound P X p g) (h : z ∈ Active P X) (ne : z ≠ g) : p ∉ z := by
  obtain ⟨zp,n,u,uz,_,sub⟩ := active_iff.mp h
  obtain ⟨i,iz,iu⟩ := exists_mem_ne (show 1 < z.card by omega) u
  exact fun pz => (mem_sdiff.mp (a.only z zp pz ne iz)).2 (sub (mem_erase.mpr ⟨iu,iz⟩))

theorem Bound.reduce (a : Bound P X p g) (ind : ∀ z ∈ P, ¬ z ⊆ X) (_m : t ∈ g.erase p) :
    Active P (swapX X p t) ⊆ Active P X := by
  intro z hz
  obtain ⟨zp,n,u,uz,uy,sub⟩ := active_iff.mp hz
  by_cases eq : z = g
  · subst z; exact a.old n
  have pz : p ∉ z := by
    intro v
    obtain ⟨i,im,ip⟩ := exists_mem_ne (s := z.erase u) (by rw [card_erase_of_mem uz]; omega) p
    have := (mem_sdiff.mp (a.only z zp v eq (mem_erase.mp im).2)).2
    exact this (mem_erase.mp ((mem_insert.mp (sub im)).resolve_left ip)).2
  have small : z.erase u ⊆ X := fun i im =>
    (mem_erase.mp ((mem_insert.mp (sub im)).resolve_left
      fun e => pz (e ▸ (mem_erase.mp im).2))).2
  by_cases ux : u ∈ X
  · have whole : z ⊆ X := by rw [← insert_erase uz]; exact insert_subset ux small
    -- An entire old edge in X is excluded by independence.
    exact False.elim (ind z zp whole)
  exact active_iff.mpr ⟨zp,n,u,uz,ux,small⟩

theorem Bound.avoidBoth (a : Bound P X p g) (m : t ∈ g.erase p)
    (eq : Active P (swapX X p t) = Active P X)
    (h : z ∈ Active P X) (ne : z ≠ g) : p ∉ z ∧ t ∉ z := by
  have pn := a.avoid h ne
  refine ⟨pn,?_⟩
  intro tz
  obtain ⟨_,_,i,iz,ix,_⟩ := active_iff.mp h
  obtain ⟨_,_,u,_,_,sub⟩ := active_iff.mp (show z ∈ Active P (swapX X p t) by rwa [eq])
  have iu : i = u := by_contra fun n => ix (mem_erase.mp
    ((mem_insert.mp (sub (mem_erase.mpr ⟨n,iz⟩))).resolve_left fun e => pn (e ▸ iz))).2
  have tn : t ≠ u := fun e => ix ((e.trans iu.symm) ▸ a.all m)
  exact (mem_erase.mp ((mem_insert.mp (sub (mem_erase.mpr ⟨tn,tz⟩))).resolve_left
    (mem_erase.mp m).1)).1 rfl

theorem change (R : Finset V) (px : p ∉ X) (tx : t ∈ X) :
    (swapX X p t ∩ R).card + (if t ∈ R then 1 else 0) =
      (X ∩ R).card + (if p ∈ R then 1 else 0) := by
  have h : X.erase t ∩ R = (X ∩ R).erase t := by ext; simp
  have new : p ∉ X.erase t ∩ R := fun m => px (mem_erase.mp (mem_inter.mp m).1).2
  have eq : (X.erase t ∩ R).card + (if t ∈ R then 1 else 0) = (X ∩ R).card := by
    rw [h]
    split
    · rw [card_erase_add_one (mem_inter.mpr ⟨tx,‹_›⟩)]
    · rw [erase_eq_of_notMem (fun m => ‹t ∉ R› (mem_inter.mp m).2),add_zero]
  unfold swapX
  by_cases pr : p ∈ R
  · rw [insert_inter_of_mem pr,card_insert_of_notMem new,ite_eq_left pr]
    omega
  rw [insert_inter_of_notMem pr,ite_eq_right pr,add_zero]
  exact eq
end BK9.F.Walk

end

/-! ## Priority -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {C H X Y Z g : Finset V}
  {p t w r : V}

def Pool (P : Finset (Finset V)) (w : V) (C X : Finset V) : Prop :=
  Palette P w C X ∧ X ⊆ verts P

def MaxHigh (P : Finset (Finset V)) (w : V) (C H X : Finset V) : Prop :=
  Pool P w C X ∧ ∀ Y, Pool P w C Y → (Y ∩ H).card ≤ (X ∩ H).card

def MinActive (P : Finset (Finset V)) (w : V) (C H X : Finset V) : Prop :=
  MaxHigh P w C H X ∧ ∀ Y, MaxHigh P w C H Y → (Active P X).card ≤ (Active P Y).card

def First (P : Finset (Finset V)) (w : V) (C H Z X : Finset V) : Prop :=
  MaxHigh P w C H X ∧ Active P X = Active P Z

theorem startPriorities (H : Finset V) (ex : ∃ X, Palette P w C X) :
    ∃ Z, MinActive P w C H Z := by
  obtain ⟨X,b⟩ := ex
  let Y := X ∩ verts P
  have eq : dropX P Y = dropX P X := by
    ext g
    simp only [dropX,mem_filter]
    exact ⟨fun h => ⟨h.1,disjoint_left.mpr fun i hi ix =>
      disjoint_left.mp h.2 hi (mem_inter.mpr ⟨ix,subset_verts h.1 hi⟩)⟩,
      fun h => ⟨h.1,h.2.mono_right inter_subset_left⟩⟩
  have pool : Pool P w C Y :=
    ⟨⟨fun g gp h => b.allow g gp (h.trans inter_subset_left),b.cx.mono_right inter_subset_left,
      fun h => b.wx (mem_inter.mp h).1,by rw [eq]; exact b.seed⟩,inter_subset_right⟩
  have max : ∃ W, MaxHigh P w C H W :=
    exists_max_of (P := Pool P w C) (fun W => (W ∩ H).card) (verts P) (fun _ b => b.2) ⟨_,pool⟩
  obtain ⟨Z,z⟩ : ∃ Z, MinActive P w C H Z :=
    exists_min_of (P := MaxHigh P w C H) (fun W => (Active P W).card) (verts P) (fun _ b => b.1.2) max
  exact ⟨Z,z⟩

theorem First.trade (s : First P w C H Z X) (z : MinActive P w C H Z)
    (d : Exterior P w r C) (h : Hole P w C X p) (ph : p ∈ H)
    (a : Bound P X p g) (m : t ∈ g.erase p) :
    t ∈ H ∧ First P w C H Z (swapX X p t) := by
  have b := s.1.1.1
  have pool : Pool P w C (swapX X p t) := ⟨a.trade b d h m,insert_subset
    (subset_verts a.mem a.src) ((erase_subset ..).trans s.1.1.2)⟩
  have le := s.1.2 _ pool
  have f := change H a.free (a.all m)
  rw [ite_eq_left ph] at f
  have th : t ∈ H := by_contra fun n => by rw [ite_eq_right n] at f; omega
  rw [ite_eq_left th] at f
  have max : MaxHigh P w C H (swapX X p t) :=
    ⟨pool,fun Y y => (s.1.2 _ y).trans (by omega)⟩
  exact ⟨th,max,eq_of_subset_of_card_le (by rw [← s.2]; exact a.reduce b.allow m) (z.2 _ max)⟩

theorem First.pair (s : First P w C H Z X) (z : MinActive P w C H Z)
    (d : Exterior P w r C) (h : Hole P w C X p) (ph : p ∈ H)
    (a : Bound P X p g) (m : t ∈ g.erase p) (size : g.card = 2) :
    p ∉ verts (Active P Z) ∧ t ∉ verts (Active P Z) ∧
      t ∈ H ∧ First P w C H Z (swapX X p t) := by
  obtain ⟨th,y⟩ := s.trade z d h ph a m
  have off : ∀ u ∈ Active P Z, p ∉ u ∧ t ∉ u := by
    intro u h
    rw [← s.2] at h
    have n := (active_iff.mp h).2.1
    exact a.avoidBoth m (y.2.trans s.2.symm) h (fun eq => by rw [eq] at n; omega)
  have pn : p ∉ verts (Active P Z) := by
    intro i
    obtain ⟨u,hu,pu⟩ := mem_verts.mp i
    exact (off u hu).1 pu
  have tn : t ∉ verts (Active P Z) := by
    intro i
    obtain ⟨u,hu,tu⟩ := mem_verts.mp i
    exact (off u hu).2 tu
  exact ⟨pn,tn,th,y⟩
end BK9.F.Walk

end

/-! ## Flow -/

section
open Finset BK9.Hyper
open BK9.Branch (bit bit_in bit_out pulse)
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {O X Z : Finset V}
  {f g : V → V → ℤ} {a b t : V}

def Forest (P : Finset (Finset V)) (O : Finset V) : Prop :=
  ∀ S ⊆ O, S.Nonempty → (∀ i ∈ S, Branch.Two P S i) → False

structure PathFlow (P : Finset (Finset V)) (O Z X : Finset V) (f : V → V → ℤ) : Prop where
  anti : ∀ i j, f i j + f j i = 0
  edge : ∀ i j, f i j ≠ 0 → i ∈ O ∧ j ∈ O ∧ OAdj P i j
  net : ∀ i ∈ O, (∑ j ∈ O, f i j) = bit X i - bit Z i

def travel (O : Finset V) (f : V → V → ℤ) := ∑ i ∈ O, ∑ j ∈ O, (f i j).natAbs

theorem PathFlow.unique (u : PathFlow P O Z X f) (v : PathFlow P O Z X g)
    (k : Forest P O) : f = g := by
  classical
  have diff (i j) (n : f i j ≠ g i j) : i ∈ O ∧ j ∈ O ∧ OAdj P i j := by
    by_cases z : f i j = 0
    · exact v.edge _ _ (fun h => n (z.trans h.symm))
    exact u.edge _ _ z
  let S := O.filter (fun i => ∃ j, f i j ≠ g i j)
  have back (i j) (n : f i j ≠ g i j) : j ∈ S :=
    mem_filter.mpr ⟨(diff i j n).2.1,i,by have := u.anti i j; have := v.anti i j; omega⟩
  funext i j
  by_contra n
  apply k S (filter_subset ..) ⟨j,back i j n⟩
  intro a ha
  obtain ⟨ao,b,ne⟩ := mem_filter.mp ha
  have bo := (diff a b ne).2.1
  have ex : ∃ c, b ≠ c ∧ f a c ≠ g a c := by
    by_contra! none
    have eq : (∑ c ∈ O, (f a c - g a c)) = f a b - g a b :=
      sum_eq_single_of_mem b bo fun c _ cb => sub_eq_zero.mpr (none c cb.symm)
    rw [sum_sub_distrib,u.net a ao,v.net a ao] at eq
    omega
  obtain ⟨c,bc,h⟩ := ex
  exact ⟨b,back a b ne,c,back a c h,bc,(diff a b ne).2.2,(diff a c h).2.2⟩

theorem PathFlow.zero (P : Finset (Finset V)) (O Z : Finset V) :
    PathFlow P O Z Z (fun _ _ => 0) :=
  ⟨fun _ _ => rfl,fun _ _ h => (h rfl).elim,fun _ _ => by simp⟩

theorem PathFlow.skip (u : PathFlow P O Z X f) (ao : a ∉ O) (to' : t ∉ O) :
    PathFlow P O Z (swapX X a t) f := by
  refine ⟨u.anti,u.edge,?_⟩
  intro i io
  rw [u.net _ io]
  simp [bit,swapX,show i ≠ a from fun e => ao (e ▸ io),show i ≠ t from fun e => to' (e ▸ io)]

theorem PathFlow.step (u : PathFlow P O Z X f) (ao : a ∈ O) (to' : t ∈ O)
    (at' : OAdj P a t) (ax : a ∉ X) (tx : t ∈ X) :
    PathFlow P O Z (swapX X a t) (fun i j => f i j + pulse a t i j) := by
  constructor
  · intro i j
    have := u.anti i j
    simp only [pulse,and_comm]
    omega
  · intro i j n
    by_cases h : f i j = 0
    · rw [h,zero_add] at n
      simp only [pulse] at n
      split_ifs at n with c d d
      · obtain ⟨rfl,rfl⟩ := c; exact ⟨ao,to',at'⟩
      · obtain ⟨rfl,rfl⟩ := c; exact ⟨ao,to',at'⟩
      · obtain ⟨rfl,rfl⟩ := d; exact ⟨to',ao,at'.symm⟩
      · exact (n rfl).elim
    exact u.edge i j h
  intro i io
  rw [sum_add_distrib,u.net _ io]
  have ne := at'.1
  by_cases ia : i = a
  · subst i
    have eq : (∑ j ∈ O, pulse a t a j) = 1 := by
      simp [pulse,ne,to']
    rw [eq,bit_out ax,bit_in (show a ∈ swapX X a t by simp [swapX])]
    omega
  by_cases it : i = t
  · subst i
    have eq : (∑ j ∈ O, pulse a t t j) = -1 := by
      simp [pulse,ne.symm,ao]
    rw [eq,bit_in tx,bit_out (show t ∉ swapX X a t by simp [swapX,ne.symm])]
    omega
  simp [pulse,ia,it,bit,swapX]

theorem PathFlow.gain (u : PathFlow P O Z X f) (ao : a ∈ O) (to' : t ∈ O)
    (n : a ≠ t) (h : 0 ≤ f a t) :
    travel O f < travel O (fun i j => f i j + pulse a t i j) := by
  have le (i j) : (f i j).natAbs ≤ (f i j + pulse a t i j).natAbs := by
    by_cases x : i = a ∧ j = t
    · obtain ⟨rfl,rfl⟩ := x
      simp [pulse,n]; omega
    by_cases y : i = t ∧ j = a
    · have e := u.anti a t
      obtain ⟨rfl,rfl⟩ := y
      simp [pulse,n.symm]; omega
    simp only [pulse,ite_eq_right x,ite_eq_right y,sub_zero,add_zero,le_refl]
  unfold travel
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => le i j) ⟨a,ao,
    sum_lt_sum (fun j _ => le a j) ⟨t,to',?_⟩⟩
  simp [pulse,n]; omega

theorem PathFlow.netTwo (u : PathFlow P O Z X f) (ao : a ∈ O) (to' : t ∈ O)
    (bt : b ≠ t) (only : ∀ i ∈ O, OAdj P a i → i = b ∨ i = t) :
    f a b + f a t = bit X a - bit Z a := by
  rw [← u.net _ ao,← sum_erase_add _ _ to']
  congr 1
  symm
  apply sum_eq_single
  · intro i hi ne
    exact by_contra fun h => (mem_erase.mp hi).1
      ((only i (mem_erase.mp hi).2 (u.edge _ _ h).2.2).resolve_left ne)
  · exact fun m => by_contra fun h => m (mem_erase.mpr ⟨bt,(u.edge _ _ h).2.1⟩)
end BK9.F.Walk

end

/-! ## Travel -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)}
  {C H X Z O g : Finset V} {p t w r : V} {f : V → V → ℤ}

def price (P : Finset (Finset V)) (Z X : Finset V) := (X ∩ (Z ∩ verts (Active P Z))).card

structure Pref (P : Finset (Finset V)) (w : V) (C H Z O X : Finset V) (f : V → V → ℤ) : Prop where
  first : First P w C H Z X
  flow : PathFlow P O Z X f
  min : ∀ Y, First P w C H Z Y → ∀ g, PathFlow P O Z Y g → price P Z X ≤ price P Z Y
  max : ∀ Y, First P w C H Z Y → ∀ g, PathFlow P O Z Y g →
    price P Z X = price P Z Y → travel O g ≤ travel O f

theorem choosePref (z : MinActive P w C H Z) (k : Forest P O) :
    ∃ X f, Pref P w C H Z O X f := by
  classical
  let S X := First P w C H Z X ∧ ∃ f, PathFlow P O Z X f
  obtain ⟨X,x,m⟩ := exists_min_of (P := S) (price P Z) (verts P) (fun _ s => s.1.1.1.2)
    ⟨Z,⟨z.1,rfl⟩,_,PathFlow.zero ..⟩
  let R Y := S Y ∧ price P Z X = price P Z Y
  have all (Y) : R Y → ∃ f, PathFlow P O Z Y f := fun u => u.1.2
  choose! flow ok using all
  obtain ⟨Y,y,n⟩ := exists_max_of (P := R) (fun W => travel O (flow W)) (verts P)
    (fun _ s => s.1.1.1.1.2) ⟨X,x,rfl⟩
  refine ⟨Y,_,y.1.1,ok Y y,fun W h g l => y.2.ge.trans (m W ⟨h,g,l⟩),?_⟩
  intro W h g l eq
  have r : R W := ⟨⟨h,g,l⟩,y.2.trans eq⟩
  rw [l.unique (ok W r) k]
  exact n W r

theorem Pref.pal (s : Pref P w C H Z O X f) : Palette P w C X := s.first.1.1.1

theorem Pref.large (s : Pref P w C H Z O X f) (z : MinActive P w C H Z)
    (off : Disjoint O (verts (Active P Z)))
    (d : Exterior P w r C) (h : Hole P w C X p) (ph : p ∈ H)
    (a : Bound P X p g) (size : 3 ≤ g.card) : p ∈ Z ∩ verts (Active P Z) := by
  have ag : g ∈ Active P Z := s.first.2 ▸ a.old size
  have subg := subset_verts ag
  refine mem_inter.mpr ⟨?_,subg a.src⟩
  by_contra n
  obtain ⟨_,_,i,ig,_,sub⟩ := active_iff.mp ag
  have ip : i = p := by_contra fun e => n (sub (mem_erase.mpr ⟨Ne.symm e,a.src⟩))
  subst i
  obtain ⟨t,tg,ne⟩ := exists_mem_ne (show 1 < g.card by omega) p
  have m := mem_erase.mpr ⟨ne,tg⟩
  have tr : t ∈ Z ∩ verts (Active P Z) := mem_inter.mpr ⟨sub m,subg tg⟩
  have nr : p ∉ Z ∩ verts (Active P Z) := fun a => n (mem_inter.mp a).1
  have eq := change (Z ∩ verts (Active P Z)) a.free (a.all m)
  rw [ite_eq_left tr,ite_eq_right nr] at eq
  have le := s.min _ (s.first.trade z d h ph a m).2 _ (s.flow.skip
    (disjoint_right.mp off (subg a.src)) (disjoint_right.mp off (subg tg)))
  unfold price at le
  omega

def Ground (P : Finset (Finset V)) (H Z : Finset V) := H \ verts (Active P Z)

theorem Pref.split (s : Pref P w C H Z O X f) (z : MinActive P w C H Z)
    (off : O ⊆ Ground P H Z)
    (d : Exterior P w r C) (h : Hole P w C X p) (ph : p ∈ H) :
    p ∈ Z ∩ verts (Active P Z) ∨ (p ∈ Ground P H Z ∧
      ∃ t ∈ X, t ∈ Ground P H Z ∧ OAdj P p t ∧
        (p ∈ O → t ∈ O → f p t < 0) ∧
        (p ∉ O → t ∉ O → Pref P w C H Z O (swapX X p t) f)) := by
  obtain ⟨_,_,_,g,a⟩ := h.info s.pal d
  by_cases large : 3 ≤ g.card
  · exact .inl (s.large z (sdiff_disjoint.mono_left off) d h ph a large)
  have := d.wf g a.mem
  have size : g.card = 2 := by omega
  obtain ⟨t,ne,eq⟩ := eq_pair_of_card_two size a.src
  have m : t ∈ g.erase p := mem_erase.mpr ⟨ne,by rw [eq]; simp⟩
  obtain ⟨pn,tn,th,y⟩ := s.first.pair z d h ph a m size
  have pt : OAdj P p t := ⟨ne.symm,eq ▸ a.mem⟩
  have same := change (Z ∩ verts (Active P Z)) a.free (a.all m)
  simp only [mem_inter,pn,tn,and_false,ite_false,add_zero] at same
  refine .inr ⟨mem_sdiff.mpr ⟨ph,pn⟩,t,a.all m,mem_sdiff.mpr ⟨th,tn⟩,pt,?_,?_⟩
  · intro po to'
    by_contra! n
    exact (s.flow.gain po to' ne.symm n).not_ge (s.max _ y _
      (s.flow.step po to' pt a.free (a.all m)) same.symm)
  intro po to'
  exact ⟨y,s.flow.skip po to',fun Y b g l => same.le.trans (s.min Y b g l),
    fun Y b g l e => s.max Y b g l (same.symm.trans e)⟩
end BK9.F.Walk

end

/-! ## Trio -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)}
  {H R X Y Z : Finset V} {p q t i j a b : V}

/-- The two ordinary high-graph hypotheses, restricted to H. -/
structure Lines (P : Finset (Finset V)) (H : Finset V) : Prop where
  two : ∀ p ∈ H, ∀ q ∈ H, ∀ t ∈ H, p ≠ t → OAdj P q p → OAdj P q t →
    ∀ i ∈ H, OAdj P q i → i = p ∨ i = t
  cycles : ∀ S ⊆ H, S.Nonempty → (∀ i ∈ S, Branch.Two P S i) → Branch.Triangle P S

structure Trio (P : Finset (Finset V)) (R : Finset V) (p q t : V) : Prop where
  a : p ∈ R
  b : q ∈ R
  c : t ∈ R
  ab : OAdj P p q
  ac : OAdj P p t
  bc : OAdj P q t

theorem Trio.rev (u : Trio P R p q t) : Trio P R q p t :=
  ⟨u.b,u.a,u.c,u.ab.symm,u.bc,u.ac⟩
theorem Trio.flip (u : Trio P R p q t) : Trio P R p t q :=
  ⟨u.a,u.c,u.b,u.ac,u.ab,u.bc.symm⟩
theorem Trio.rot (u : Trio P R p q t) : Trio P R t p q := u.flip.rev

theorem Trio.only (u : Trio P R p q t) (l : Lines P H) (sub : R ⊆ H)
    (ih : i ∈ H) (pi : OAdj P p i) : i = q ∨ i = t :=
  l.two q (sub u.b) p (sub u.a) t (sub u.c) u.bc.1 u.ab u.ac i ih pi

theorem Trio.all (u : Trio P R p q t) (l : Lines P H) (sub : R ⊆ H)
    (ih : i ∈ H) (pi : OAdj P p i) : ∃ j, Trio P R p i j := by
  rcases u.only l sub ih pi with rfl|rfl
  · exact ⟨_,u⟩
  exact ⟨_,u.flip⟩

def On (P : Finset (Finset V)) (R : Finset V) (p : V) : Prop := ∃ q t, Trio P R p q t

noncomputable def plain (P : Finset (Finset V)) (R : Finset V) :=
  by classical exact R.filter (fun i => ¬ On P R i)

theorem mem_plain : p ∈ plain P R ↔ p ∈ R ∧ ¬ On P R p := by classical exact mem_filter

theorem Lines.forest (l : Lines P H) (sub : R ⊆ H) : Forest P (plain P R) := by
  intro S s ne two
  have r : S ⊆ R := fun _ m => (mem_plain.mp (s m)).1
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := l.cycles S (r.trans sub) ne two
  exact (mem_plain.mp (s ha)).2 ⟨b,c,r ha,r hb,r hc,ab,ac,bc⟩

theorem Lines.along (l : Lines P H) (sub : R ⊆ H) (m : p ∈ plain P R)
    (qr : q ∈ R) (e : OAdj P p q) : q ∈ plain P R := by
  refine mem_plain.mpr ⟨qr,?_⟩
  rintro ⟨a,b,u⟩
  obtain ⟨j,v⟩ := u.all l sub (sub (mem_plain.mp m).1) e.symm
  exact (mem_plain.mp m).2 ⟨q,j,v.rev⟩

theorem Trio.out (u : Trio P R p q t) : p ∉ plain P R :=
  fun m => (mem_plain.mp m).2 ⟨_,_,u⟩

def touch (X : Finset V) (p q t : V) : Prop := p ∈ X ∨ q ∈ X ∨ t ∈ X

def Same (P : Finset (Finset V)) (R Y X : Finset V) : Prop :=
  ∀ p q t, Trio P R p q t → (touch Y p q t ↔ touch X p q t)

theorem Trio.near (u : Trio P R p q t) (l : Lines P H) (sub : R ⊆ H)
    (ih : i ∈ H) (e : OAdj P a i) (m : a = p ∨ a = q ∨ a = t) : i = p ∨ i = q ∨ i = t := by
  rcases m with rfl|rfl|rfl
  · exact .inr (u.only l sub ih e)
  · rcases u.rev.only l sub ih e with rfl|rfl <;> simp
  rcases u.rot.only l sub ih e with rfl|rfl <;> simp

theorem Same.exchange (s : Same P R Y X) (l : Lines P H) (sub : R ⊆ H)
    (ah : a ∈ H) (bh : b ∈ H) (e : OAdj P a b) (bx : b ∈ X) :
    Same P R Y (swapX X a b) := by
  intro p q t u
  rw [s _ _ _ u]
  have ab := u.near l sub bh e
  have ba := u.near l sub ah e.symm
  simp only [touch,swapX,mem_insert,mem_erase]
  grind

noncomputable def marks (P : Finset (Finset V)) (R X : Finset V) :=
  by classical exact P.filter (fun g => ∃ p q t, Trio P R p q t ∧ touch X p q t ∧ g = {p,q})

theorem marks_sub : marks P R X ⊆ P := by classical exact filter_subset ..

theorem mem_marks {g : Finset V} : g ∈ marks P R X ↔
    ∃ p q t, Trio P R p q t ∧ touch X p q t ∧ g = {p,q} := by
  classical
  rw [marks,mem_filter]
  refine ⟨And.right,fun i => ⟨?_,i⟩⟩
  obtain ⟨_,_,_,u,_,rfl⟩ := i
  exact u.ab.2

theorem marked_at {g : Finset V} (m : g ∈ marks P R X) (pg : p ∈ g) :
    ∃ q t, Trio P R p q t ∧ touch X p q t ∧ g = {p,q} := by
  obtain ⟨a,b,c,u,h,rfl⟩ := mem_marks.mp m
  rcases mem_insert.mp pg with rfl|pb
  · exact ⟨_,_,u,h,rfl⟩
  rw [mem_singleton.mp pb]
  exact ⟨_,_,u.rev,by unfold touch at *; tauto,pair_comm ..⟩

theorem marked : p ∈ verts (marks P R X) ↔ ∃ q t, Trio P R p q t ∧ touch X p q t := by
  constructor
  · intro m
    obtain ⟨g,gm,pg⟩ := mem_verts.mp m
    obtain ⟨q,t,u,h,_⟩ := marked_at gm pg
    exact ⟨q,t,u,h⟩
  rintro ⟨q,t,u,h⟩
  exact mem_verts.mpr ⟨_,mem_marks.mpr ⟨p,q,t,u,h,rfl⟩,mem_insert_self ..⟩

theorem Trio.tag (u : Trio P R p q t) (l : Lines P H) (sub : R ⊆ H) (h : touch X p q t) :
    Triangle (marks P R X) p q t := by
  refine ⟨mem_marks.mpr ⟨_,_,_,u,h,rfl⟩,?_⟩
  intro g m pg
  obtain ⟨i,j,v,_,rfl⟩ := marked_at m pg
  rcases u.only l sub (sub v.b) v.ab with rfl|rfl <;> simp

theorem match_tag (l : Lines P H) (sub : R ⊆ H) (s : Same P R Y X)
    (m : p ∈ verts (marks P R Y)) (qh : q ∈ H) (e : OAdj P p q)
    (px : p ∉ X) (qx : q ∉ X) : ∃ t ∈ X, Trio P R p q t ∧ touch Y p q t := by
  obtain ⟨a,b,u,h⟩ := marked.mp m
  have hx := (s _ _ _ u).mp h
  rcases u.only l sub qh e with rfl|rfl
  · exact ⟨_,((hx.resolve_left px).resolve_left qx),u,h⟩
  exact ⟨_,((hx.resolve_left px).resolve_right qx),u.flip,by unfold touch at *; tauto⟩
end BK9.F.Walk

end

/-! ## Separation -/

section
open Finset BK9.Hyper
open BK9.Branch (bit bit_in bit_out)
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {H C X Y Z : Finset V}
  {p q t w r : V}

def Chosen (P : Finset (Finset V)) (w : V) (C H Z Y X : Finset V) : Prop :=
  (∃ f, Pref P w C H Z (plain P (Ground P H Z)) X f) ∧ Same P (Ground P H Z) Y X

theorem Chosen.pal (s : Chosen P w C H Z Y X) : Palette P w C X := s.1.choose_spec.pal

theorem Hole.off (h : Hole P w C X p) : p ∉ X :=
  outside (hdeg_pos_iff.mp (show 0 < hdeg (dropX P X) p by rw [h.2]; decide))

theorem plain_sub : plain P (Ground P H Z) ⊆ Ground P H Z :=
  fun _ m => (mem_plain.mp m).1

theorem ground_sub : Ground P H Z ⊆ H := sdiff_subset

theorem Chosen.inward (s : Chosen P w C H Z Y X) (z : MinActive P w C H Z)
    (l : Lines P H) (d : Exterior P w r C)
    {f} (pf : Pref P w C H Z (plain P (Ground P H Z)) X f)
    (h : Hole P w C X p) (ph : p ∈ H) (qh : q ∈ H) (e : OAdj P p q)
    (qx : q ∉ X) (pm : p ∉ verts (marks P (Ground P H Z) Y)) :
    1 ≤ bit Z p + f p q := by
  rcases pf.split z plain_sub d h ph with m|⟨pr,t,tx,tr,pt,neg,_⟩
  · have eq : f p q = 0 := by_contra fun n =>
      (mem_sdiff.mp (plain_sub (pf.flow.edge p q n).1)).2 (mem_inter.mp m).2
    rw [eq,bit_in (mem_inter.mp m).1]
    decide
  have po : p ∈ plain P (Ground P H Z) := by
    refine mem_plain.mpr ⟨pr,?_⟩
    rintro ⟨a,b,u⟩
    obtain ⟨j,v⟩ := u.all l ground_sub (ground_sub tr) pt
    exact pm (marked.mpr ⟨t,j,v,(s.2 _ _ _ v).mpr (.inr (.inl tx))⟩)
  have ft := neg po (l.along ground_sub po tr pt)
  have qt : q ≠ t := fun eq => qx (eq ▸ tx)
  have net := pf.flow.netTwo po (l.along ground_sub po tr pt) qt
    (fun i io => l.two q qh p ph t (ground_sub tr) qt e pt i (ground_sub (plain_sub io)))
  rw [bit_out h.off] at net
  omega

/-- The sum of the two endpoint comparisons contradicts independence of Z. -/
theorem Chosen.separate (s : Chosen P w C H Z Y X) (z : MinActive P w C H Z)
    (l : Lines P H) (d : Exterior P w r C)
    (h : Hole P w C X p) (k : Hole P w C X q) (ph : p ∈ H) (qh : q ∈ H) (e : OAdj P p q)
    (pm : p ∉ verts (marks P (Ground P H Z) Y))
    (qm : q ∉ verts (marks P (Ground P H Z) Y)) : False := by
  obtain ⟨f,pf⟩ := s.1
  have := s.inward z l d pf h ph qh e k.off pm
  have := s.inward z l d pf k qh ph e.symm h.off qm
  have := pf.flow.anti p q
  have bound : bit Z p + bit Z q ≤ 1 := by
    have n : p ∈ Z → q ∉ Z := fun m a => z.1.1.1.allow _ e.2 (pair_subset_of_mem m a)
    unfold bit
    split_ifs <;> first | decide | exact (n ‹_› ‹_›).elim
  omega

theorem Chosen.trade (s : Chosen P w C H Z Y X) (z : MinActive P w C H Z)
    (l : Lines P H) (d : Exterior P w r C)
    (u : Trio P (Ground P H Z) p q t) (h : Hole P w C X p) (qx : q ∉ X) :
    Chosen P w C H Z Y (swapX X p t) := by
  obtain ⟨f,pf⟩ := s.1
  rcases pf.split z plain_sub d h (ground_sub u.a) with m|⟨_,i,ix,ir,pi,_,go⟩
  · exact ((mem_sdiff.mp u.a).2 (mem_inter.mp m).2).elim
  have e := (u.only l ground_sub (ground_sub ir) pi).resolve_left (fun eq => qx (eq ▸ ix))
  subst i
  exact ⟨⟨f,go u.out u.rot.out⟩,s.2.exchange l ground_sub (ground_sub u.a) (ground_sub u.c) u.ac ix⟩

def NoCommon (P : Finset (Finset V)) (C H : Finset V) : Prop :=
  ∀ p q t, Trio P H p q t → ∀ v, Shaded (del P v) C →
    ({p,v} : Finset V) ∈ P → ({q,v} : Finset V) ∈ P → ({t,v} : Finset V) ∉ P

theorem Chosen.counted (s : Chosen P w C H Z Y X) (z : MinActive P w C H Z)
    (l : Lines P H) (d : Exterior P w r C) (no : NoCommon P C H)
    (ph : p ∈ H) (qh : q ∈ H) (e : OAdj P p q)
    (a : Possible (dropX P X) w (cut P X C) p) (b : Possible (dropX P X) w (cut P X C) q)
    (m : p ∈ verts (marks P (Ground P H Z) Y) ∨ q ∈ verts (marks P (Ground P H Z) Y)) :
    let M := marks P (Ground P H Z) Y
    ∃ t ∈ X, Triangle M p q t ∧ Triangle M q p t ∧ Triangle M t p q ∧ Triangle M t q p ∧
      (hdeg (dropX P X) p = 5 → Chosen P w C H Z Y (swapX X p t)) ∧
      (hdeg (dropX P X) q = 5 → Chosen P w C H Z Y (swapX X q t)) ∧
      ∀ v, Shaded (del P v) C → ({p,v} : Finset V) ∈ P → ({q,v} : Finset V) ∈ P →
        ({t,v} : Finset V) ∉ P := by
  have px : p ∉ X := by obtain ⟨_,_,g⟩ := a; exact outside g.1.1
  have qx : q ∉ X := by obtain ⟨_,_,g⟩ := b; exact outside g.1.1
  have ex : ∃ t ∈ X, Trio P (Ground P H Z) p q t ∧ touch Y p q t := by
    rcases m with m|m
    · exact match_tag l ground_sub s.2 m qh e px qx
    obtain ⟨t,tx,u,y⟩ := match_tag l ground_sub s.2 m ph e.symm qx px
    exact ⟨_,tx,u.rev,by unfold touch at *; tauto⟩
  obtain ⟨t,tx,u,y⟩ := ex
  exact ⟨_,tx,u.tag l ground_sub y,u.rev.tag l ground_sub (by unfold touch at *; tauto),
    u.rot.tag l ground_sub (by unfold touch at *; tauto),
    u.rot.flip.tag l ground_sub (by unfold touch at *; tauto),
    fun h => s.trade z l d u ⟨a,h⟩ qx,fun h => s.trade z l d u.rev ⟨b,h⟩ px,
    no p q t ⟨ph,qh,ground_sub u.c,u.ab,u.ac,u.bc⟩⟩
end BK9.F.Walk

end

/-! ## Selected -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P L : Finset (Finset V)} {C H T : Finset V}
  {p q e x w r : V}

theorem select (d : Exterior (dropX L T) w r C) (ex : ∃ X, Palette (dropX L T) w C X)
    (l : Lines (dropX L T) H) (no : NoCommon (dropX L T) C H)
    (high : ∀ i ∈ H, hdeg L i = 6)
    (all : ∀ i ∈ verts (dropX L T), Shaded (del (dropX L T) i) C → hdeg L i = 6 → i ∈ H) :
    Control L T C w := by
  let P := dropX L T
  obtain ⟨Z,z⟩ := startPriorities H ex
  obtain ⟨Y,f,s⟩ := choosePref z (l.forest (ground_sub (Z := Z) (P := P)))
  refine ⟨Chosen P w C H Z Y,marks P (Ground P H Z) Y,
    ⟨Y,⟨_,s⟩,fun _ _ _ _ => Iff.rfl⟩,marks_sub,?_,fun _ u => u.pal,?_⟩
  · intro i m
    obtain ⟨_,_,u,_⟩ := marked.mp m
    exact high i (ground_sub u.a)
  intro X g
  dsimp only
  intro p q a b pq edge pl ql
  have ph := all p (subset_verts (drop_sub edge) (mem_insert_self ..)) (g.pal.shaded a) pl
  have qh := all q (subset_verts (drop_sub edge) (by simp)) (g.pal.shaded b) ql
  have ed : OAdj P p q := ⟨pq,drop_sub edge⟩
  exact ⟨fun i j m n => g.separate z l d ⟨a,m⟩ ⟨b,n⟩ ph qh ed i j,
    g.counted z l d no ph qh ed a b⟩

noncomputable def highs (L : Finset (Finset V)) :=
  by classical exact (verts L).filter fun i => High L i

theorem mem_highs : p ∈ highs L ↔ High L p := by
  classical
  rw [highs,mem_filter]
  exact ⟨And.right,fun h => ⟨hdeg_pos_iff.mp (by rw [h.2]; decide),h⟩⟩

theorem Lines.drop (l : Lines L (highs L)) (T : Finset V) :
    Lines (dropX L T) (highs L \ T) := by
  have up {p q} (h : OAdj (dropX L T) p q) : OAdj L p q := ⟨h.1,drop_sub h.2⟩
  refine ⟨fun p a q b t c pt pq qt i m e =>
    l.two p (sdiff_subset a) q (sdiff_subset b) t (sdiff_subset c) pt (up pq) (up qt)
      i (sdiff_subset m) (up e),?_⟩
  intro S s ne two
  have old : ∀ i ∈ S, Branch.Two L S i := by
    intro i m
    obtain ⟨a,ha,b,hb,ab,ia,ib⟩ := two i m
    exact ⟨_,ha,_,hb,ab,up ia,up ib⟩
  have down (p) (hp : p ∈ S) (q) (hq : q ∈ S) (h : OAdj L p q) : OAdj (dropX L T) p q := by
    refine ⟨h.1,mem_filter.mpr ⟨h.2,?_⟩⟩
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨(mem_sdiff.mp (s hp)).2,(mem_sdiff.mp (s hq)).2⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := l.cycles S (s.trans sdiff_subset) ne old
  exact ⟨a,ha,b,hb,c,hc,down _ ha _ hb ab,down _ ha _ hc ac,down _ hb _ hc bc⟩

/-- Every removable common neighbour of a high triangle avoiding T
outside T is one of the required contacts. -/
def Covered (L : Finset (Finset V)) (T C : Finset V) : Prop :=
  ∀ p q t, Trio L (highs L \ T) p q t → ∀ v ∉ T, Rem L 5 v →
    ({p,v} : Finset V) ∈ L → ({q,v} : Finset V) ∈ L → ({t,v} : Finset V) ∈ L → v ∈ C

theorem Pattern.excludeCommon (a : Pattern L T C e x r) (cov : Covered L T C)
    (d : Exterior (dropX L T) w r C) : NoCommon (dropX L T) C (highs L \ T) := by
  intro p q t u v sv pv qv tv
  have tri : Trio L (highs L \ T) p q t :=
    ⟨u.a,u.b,u.c,⟨u.ab.1,drop_sub u.ab.2⟩,⟨u.ac.1,drop_sub u.ac.2⟩,⟨u.bc.1,drop_sub u.bc.2⟩⟩
  have vc := cov _ _ _ tri v (outside (subset_verts pv (by simp))) (a.pins.lift sv)
    (drop_sub pv) (drop_sub qv) (drop_sub tv)
  have eq := d.forbid v sv vc
  subst v
  have h := mem_highs.mp (mem_sdiff.mp u.a).1
  have k := a.low p pv h.1
  rw [h.2] at k
  contradiction

theorem Pattern.control (a : Pattern L T C e x r) (l : Lines L (highs L))
    (cov : Covered L T C) (d : Exterior (dropX L T) w r C)
    (ex : ∃ X, Palette (dropX L T) w C X) : Control L T C w :=
  select d ex (l.drop T) (a.excludeCommon cov d)
    (fun _ m => (mem_highs.mp (mem_sdiff.mp m).1).2)
    (fun _ m s h => mem_sdiff.mpr ⟨mem_highs.mpr ⟨a.pins.lift s,h⟩,outside m⟩)

/-- C073 through the end of §4. No optimization hypotheses. -/
theorem Pattern.ordinaryOutput (a : Pattern L T C e x r) (l : Lines L (highs L))
    (cov : Covered L T C) : Ordinary L (insert r (T.erase e)) :=
  a.walk (fun _ => a.control l cov)
end BK9.F.Walk

end

/-! ## Shadow -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L J : Finset (Finset V)} {A T : Finset V}
  {e i j p q : V}

structure Shadow (L J : Finset (Finset V)) (e : V) : Prop where
  wf : WF J
  fail : ¬ HCol J 5
  rem : ∀ i, Rem J 5 i → Rem L 5 i
  deg : ∀ i, hdeg J i ≤ hdeg L i
  atE : ∀ g ∈ J, e ∈ g → g.card = 2
  pair : ∀ i j, ({i,j} : Finset V) ∈ L → ({i,j} : Finset V) ∈ J
  away : ∀ g ∈ J, e ∉ g → g ∈ L

theorem shadow (wf : WF L) (fail : ¬ HCol L 5) (e : V) : ∃ J, Shadow L J e := by
  classical
  let f (g : Finset V) : Finset V := if e ∈ g then {e,pick e g} else g
  let J := L.image f
  have sub (g) (h : g ∈ L) : f g ⊆ g := by
    unfold f
    split
    · exact pair_subset_of_mem ‹_› (pick_spec (wf _ h) ‹_›).1
    exact Subset.refl _
  have card (g) (h : g ∈ L) (m : e ∈ g) : (f g).card = 2 := by
    have n := (pick_spec (wf _ h) m).2
    simp [f,m,n.symm]
  have back (K : Finset (Finset V)) (s : K ⊆ L)
      (col : HCol (K.image f) 5) : HCol K 5 := by
    obtain ⟨c,d,b⟩ := col
    refine ⟨c,d,?_⟩
    intro g hg
    obtain ⟨u,hu,v,hv,n⟩ := b _ (mem_image_of_mem f hg)
    exact ⟨u,sub _ (s hg) hu,v,sub _ (s hg) hv,n⟩
  refine ⟨J,?_,fun c => fail (back L (Subset.refl _) c),?_,?_,?_,?_,?_⟩
  · intro z zh
    obtain ⟨g,h,rfl⟩ := mem_image.mp zh
    by_cases m : e ∈ g
    · exact (card _ h m).ge
    simpa [f,m] using wf g h
  · intro i h
    have sm : del L i ⊆ L := filter_subset ..
    apply back _ sm
    apply HCol.mono h
    intro z m
    obtain ⟨g,hg,rfl⟩ := mem_image.mp m
    exact mem_del.mpr ⟨mem_image_of_mem f (sm hg),
      fun m => (mem_del.mp hg).2 (sub _ (sm hg) m)⟩
  · intro i
    apply card_le_card_of_surjOn f
    intro z m
    obtain ⟨k,a⟩ := mem_filter.mp m
    obtain ⟨g,h,rfl⟩ := mem_image.mp k
    exact ⟨_,mem_filter.mpr ⟨h,sub _ h a⟩,rfl⟩
  · intro z zh m
    obtain ⟨g,h,rfl⟩ := mem_image.mp zh
    exact card _ h (sub _ h m)
  · intro i j h
    refine mem_image.mpr ⟨_,h,?_⟩
    by_cases m : e ∈ ({i,j} : Finset V)
    · exact eq_of_subset_of_card_le (sub _ h) (by rw [card _ h m]; exact card_le_two)
    simp [f,m]
  intro z zh m
  obtain ⟨g,h,rfl⟩ := mem_image.mp zh
  by_cases i : e ∈ g
  · simp [f,i] at m
  simpa [f,i] using h

theorem Shadow.old (s : Shadow L J e) (ie : i ≠ e) (je : j ≠ e)
    (ed : OAdj J i j) : OAdj L i j :=
  ⟨ed.1,s.away _ ed.2 (by simp [ie.symm,je.symm])⟩

theorem Shadow.high (s : Shadow L J e) (m : Branch.Bound L) (low : hdeg L e ≤ 5)
    (h : i ∈ highs J) : i ∈ highs L ∧ i ≠ e := by
  obtain ⟨r,d⟩ := mem_highs.mp h
  have ri := s.rem _ r
  have := m.deg6 i ri
  have := s.deg i
  exact ⟨mem_highs.mpr ⟨ri,by omega⟩,fun eq => by subst i; omega⟩

theorem Shadow.lines (s : Shadow L J e) (m : Branch.Bound L) (low : hdeg L e ≤ 5)
    (l : Lines L (highs L)) : Lines J (highs J) := by
  have hi := fun {i} (h : i ∈ highs J) => s.high m low h
  have ed := fun {i j} (h : i ∈ highs J) (k : j ∈ highs J) => s.old (hi h).2 (hi k).2
  refine ⟨fun p a q b t c pt pq qt i h k =>
    l.two p (hi a).1 q (hi b).1 t (hi c).1 pt (ed b a pq) (ed b c qt)
      i (hi h).1 (ed b h k),?_⟩
  intro S sub ne two
  have u : ∀ i ∈ S, Branch.Two L S i := by
    intro i a
    obtain ⟨j,b,k,c,n,ij,ik⟩ := two i a
    exact ⟨_,b,_,c,n,ed (sub a) (sub b) ij,ed (sub a) (sub c) ik⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := l.cycles S (fun _ h => (hi (sub h)).1) ne u
  exact ⟨a,ha,b,hb,c,hc,⟨ab.1,s.pair _ _ ab.2⟩,⟨ac.1,s.pair _ _ ac.2⟩,⟨bc.1,s.pair _ _ bc.2⟩⟩

theorem Shadow.lift (s : Shadow L J e) (m : Branch.Bound L) (ea : ∃ a ∈ A, ({e,a} : Finset V) ∈ L)
    (o : Ordinary J A) : Ordinary L A := by
  have r (i) (h : Remote J A i) : Remote L A i :=
    ⟨s.rem _ h.1,h.2.1,fun j a b => h.2.2 _ a (s.pair _ _ b)⟩
  have ne (i) (h : Remote J A i) : i ≠ e := by
    rintro rfl
    obtain ⟨a,b,c⟩ := ea
    exact (r _ h).2.2 _ b c
  have go (Q : Finset V) (all : ∀ i ∈ Q, Remote J A i)
      {i j} (a : i ∈ Q) (b : j ∈ Q) (h : ({i,j} : Finset V) ∈ J) : ({i,j} : Finset V) ∈ L :=
    s.away _ h (by simp [(ne _ (all _ a)).symm,(ne _ (all _ b)).symm])
  rcases o with ⟨Q,n,cl,all⟩|⟨h,z,y,q,t,all,dq,dt,qt,n,hz,hy,zy,hq,zq,yq,ht,zt,yt⟩
  · exact .inl ⟨_,n,fun i a j b e => go Q all a b (cl i a j b e),fun i a => r i (all i a)⟩
  have liftdeg (i) (h : Remote J A i) (d : hdeg J i = 6) : hdeg L i = 6 :=
    le_antisymm (m.deg6 _ (r _ h).1) (d ▸ s.deg i)
  refine .inr ⟨h,z,y,q,t,fun i a => r _ (all i a),liftdeg q (all _ (by simp)) dq,
    liftdeg t (all _ (by simp)) dt,qt,fun e => n (s.pair _ _ e),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply go _ all <;> first | assumption | simp
end BK9.F.Walk

end

/-! ## Scene -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L J : Finset (Finset V)} {A F T : Finset V}
  {e i j p q r : V}

/-- F lists the other low neighbours of exceptional triangles. It suffices
that each is adjacent to e, without assuming mutual adjacency. -/
structure Scene (L : Finset (Finset V)) (A F : Finset V) (e : V) : Prop where
  bound : Branch.Bound L
  lines : Lines L (highs L)
  size : A.card = 3
  cl : OClique L A
  high : A ⊆ highs L
  pairs : ∀ a ∈ A, ∀ g ∈ L, a ∈ g → g.card = 2
  low : hdeg L e ≤ 5
  adj : ∀ i ∈ A, ({e,i} : Finset V) ∈ L
  only : ∀ v ∉ insert e A, Rem L 5 v → ∃ a ∈ A, ({a,v} : Finset V) ∉ L
  other : F.Nonempty
  more : ∀ i ∈ F, i ∉ insert e A ∧ hdeg L i ≤ 5 ∧ ({e,i} : Finset V) ∈ L
  all : ∀ a b c, Trio L (highs L) a b c → ∀ v, v ≠ e → Rem L 5 v →
    ({a,v} : Finset V) ∈ L → ({b,v} : Finset V) ∈ L → ({c,v} : Finset V) ∈ L → v ∈ F

def Paint (L : Finset (Finset V)) (A F : Finset V) (e : V) : Prop :=
  ∃ c : V → ℕ, (∀ i, c i < 5) ∧ (∀ i ∈ F, c i < 2) ∧
    (∀ a ∈ A, ∀ i ∉ insert e A, ({a,i} : Finset V) ∈ L → c i < 2) ∧
    ∀ g ∈ dropX L (insert e A), ∃ u ∈ g, ∃ v ∈ g, c u ≠ c v

theorem Scene.ne (a : Scene L A F e) : e ∉ A := by
  intro h
  have := (mem_highs.mp (a.high h)).2
  have := a.low
  omega

theorem Scene.clique (a : Scene L A F e) (s : Shadow L J e) :
    OClique J (insert e A) := by
  intro i im j jm n
  apply s.pair
  rcases mem_insert.mp im with rfl|h
  · exact a.adj _ ((mem_insert.mp jm).resolve_left n.symm)
  rcases mem_insert.mp jm with rfl|k
  · rw [pair_comm]; exact a.adj _ h
  exact a.cl i h j k n

theorem Scene.count (a : Scene L A F e) (s : Shadow L J e) :
    (qrest J (insert e A) e).card ≤ 2 := by
  have d := qrest_card (a.clique s) (mem_insert_self ..)
  rw [card_insert_of_notMem a.ne,a.size] at d
  have := s.deg e
  have := a.low
  omega

theorem Scene.simple (a : Scene L A F e) (s : Shadow L J e) (m : i ∈ insert e A)
    (g) (h : g ∈ J) (b : i ∈ g) : g.card = 2 := by
  by_cases eg : e ∈ g
  · exact s.atE _ h eg
  exact a.pairs i ((mem_insert.mp m).resolve_left (fun eq => eg (eq ▸ b))) _ (s.away _ h eg) b

theorem Scene.lowAt (a : Scene L A F e) (s : Shadow L J e)
    (ia : i ∈ A) (joff : j ∉ insert e A) (m : Rem J 5 j)
    (ed : ({i,j} : Finset V) ∈ J) : hdeg J j ≤ 5 := by
  have r := s.rem _ m
  have sub := s.deg j
  have cap := a.bound.deg6 j r
  by_contra! hi
  have jh := mem_highs.mpr (show High L j from ⟨r,by omega⟩)
  have ij : OAdj L i j :=
    s.old (fun h => a.ne (h ▸ ia)) (fun h => joff (mem_insert.mpr (.inl h)))
      ⟨fun h => joff (mem_insert_of_mem (h ▸ ia)),ed⟩
  have enough : ∀ u ∈ A.erase i, OAdj L i u := fun u hu =>
    ⟨(mem_erase.mp hu).1.symm,a.cl _ ia _ (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm⟩
  obtain ⟨u,ui⟩ := card_pos.mp (by rw [card_erase_of_mem ia,a.size]; decide : 0 < (A.erase i).card)
  obtain ⟨v,vi,vu⟩ := exists_mem_ne (by rw [card_erase_of_mem ia,a.size]; decide :
    1 < (A.erase i).card) u
  have ua := (mem_erase.mp ui).2
  have va := (mem_erase.mp vi).2
  apply joff
  rcases a.lines.two u (a.high ua) i (a.high ia) v (a.high va) vu.symm (enough _ ui)
    (enough _ vi) j jh ij with rfl|rfl <;> exact mem_insert_of_mem ‹_›

theorem extra_pair (ed : ({e,i} : Finset V) ∈ J) (off : i ∉ insert e A) :
    ({e,i} : Finset V) ∈ qrest J (insert e A) e := by
  refine mem_qrest.mpr ⟨ed,mem_insert_self ..,?_⟩
  intro j h n eq
  have m : i ∈ ({e,j} : Finset V) := by rw [← eq]; simp
  rcases mem_insert.mp m with rfl|m
  · exact off (mem_insert_self ..)
  exact off ((mem_singleton.mp m).symm ▸ h)

theorem Scene.spare (a : Scene L A F e) (s : Shadow L J e) :
    ∃ x, ∀ i ∉ insert e A, ({e,i} : Finset V) ∈ J → i ∈ F ∨ i = x := by
  obtain ⟨f,hf⟩ := a.other
  obtain ⟨off,_,ed⟩ := a.more _ hf
  have m := extra_pair (s.pair _ _ ed) off
  let Q := (qrest J (insert e A) e).erase {e,f}
  have small : Q.card ≤ 1 := by
    unfold Q
    rw [card_erase_of_mem m]
    have := a.count s
    omega
  rcases Q.eq_empty_or_nonempty with empty|⟨g,hg⟩
  · refine ⟨e,fun i n h => .inl ?_⟩
    have eq : ({e,i} : Finset V) = {e,f} := by_contra fun k =>
      (by have : ({e,i} : Finset V) ∈ Q := mem_erase.mpr ⟨k,extra_pair h n⟩
          rw [empty] at this; contradiction)
    have in' : i ∈ ({e,f} : Finset V) := by rw [← eq]; simp
    have ne : i ≠ e := fun h => n (mem_insert.mpr (.inl h))
    rwa [mem_singleton.mp ((mem_insert.mp in').resolve_left ne)]
  obtain ⟨x,xe,eq⟩ := eq_pair_of_card_two (s.atE _
    (mem_qrest.mp (mem_erase.mp hg).2).1 (mem_qrest.mp (mem_erase.mp hg).2).2.1)
    (mem_qrest.mp (mem_erase.mp hg).2).2.1
  refine ⟨x,fun i n h => ?_⟩
  have ne : i ≠ e := fun h => n (mem_insert.mpr (.inl h))
  by_cases k : ({e,i} : Finset V) = {e,f}
  · have in' : i ∈ ({e,f} : Finset V) := by rw [← k]; simp
    exact .inl ((mem_singleton.mp ((mem_insert.mp in').resolve_left ne)).symm ▸ hf)
  have side := mem_erase.mpr ⟨k,extra_pair h n⟩
  have eq' : ({e,i} : Finset V) = {e,x} := (card_le_one.mp small _ side _ hg).trans eq
  have in' : i ∈ ({e,x} : Finset V) := by rw [← eq']; simp
  exact .inr (mem_singleton.mp ((mem_insert.mp in').resolve_left ne))
end BK9.F.Walk

end
