import HighSeven.Labels

/-! ## Optimal -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {x y w r : V}
  {A B C : Finset V} {fee : Finset V → ℕ}

/-- Both orderings of a physical split are recorded. -/
def Legal (E : Finset (Finset V)) (w : V) (C : Finset V) (x : V) (A B : Finset V) : Prop :=
  Split E x A B ∧ ((w ∈ insert x A ∧ C ⊆ insert x B) ∨ (w ∈ insert x B ∧ C ⊆ insert x A))

def Possible (E : Finset (Finset V)) (w : V) (C : Finset V) (x : V) : Prop :=
  ∃ A B, Legal E w C x A B

/-- x can go into the first palette, preserving all position constraints. -/
def Directed (E : Finset (Finset V)) (w : V) (C : Finset V) (x : V) (A B : Finset V) : Prop :=
  Split E x A B ∧ ((w ∈ insert x A ∧ C ⊆ B) ∨ (w ∈ B ∧ C ⊆ insert x A))

structure Data (E : Finset (Finset V)) (w r : V) (C : Finset V) : Prop where
  wf : WF E
  blocked : Blocked E C
  seed : ∃ x, Possible E w C x
  cap : ∀ x, Possible E w C x → hdeg E x ≤ 5
  forbid : ∀ x, Possible E w C x → x ∈ C → x = r
  rc : r ∈ C
  wc : w ∉ C
  wr : ({w,r} : Finset V) ∈ E
  dw : Possible E w C w → hdeg E w ≤ 4
  dr : hdeg E r ≤ 3
  shades : ∃ c : V → ℕ, (∀ i, c i < 2) ∧
    ∀ i j, ({r,i} : Finset V) ∈ E → ({r,j} : Finset V) ∈ E → ({i,j} : Finset V) ∈ E → c i ≠ c j

theorem Legal.flip (l : Legal E w C x A B) : Legal E w C x B A := ⟨l.1.symm,l.2.symm⟩

theorem Directed.legal (d : Directed E w C x A B) : Legal E w C x A B := by
  refine ⟨d.1,d.2.imp ?_ ?_⟩
  · exact fun m => ⟨m.1,m.2.trans (subset_insert ..)⟩
  exact fun m => ⟨mem_insert_of_mem m.1,m.2⟩

theorem Directed.fail (d : Directed E w C x A B) (b : Blocked E C) :
    ¬ HCol (inside E (insert x A)) 2 :=
  d.2.elim (fun m => b.left d.1 m.2) (fun m => b.right d.1.symm m.2)

theorem Directed.shift (d : Directed E w C x A B) (u : y ∈ insert x A)
    (s : Split E y ((insert x A).erase y) B) : Directed E w C y ((insert x A).erase y) B := by
  exact ⟨s,by rw [insert_erase u]; exact d.2⟩

theorem Legal.both (l : Legal E w C x A B) (xc : x ∉ C) (xw : x ≠ w) :
    Directed E w C x A B := by
  refine ⟨l.1,l.2.imp ?_ ?_⟩
  · exact fun m => ⟨m.1,fun u hu => (mem_insert.mp (m.2 hu)).resolve_left (fun eq => xc (eq ▸ hu))⟩
  exact fun m => ⟨(mem_insert.mp m.1).resolve_left xw.symm,m.2⟩

theorem Data.side (d : Data E w r C) (l : Legal E w C x A B) :
    (Directed E w C x A B ∧ hdeg (inside E (insert x A)) x = 2) ∨
    (Directed E w C x B A ∧ hdeg (inside E (insert x B)) x = 2) := by
  have poss : Possible E w C x := ⟨_,_,l⟩
  have bound := d.cap _ poss
  have sum := l.1.side_add_le d.wf
  have lo (J K : Finset V) (a : Directed E w C x J K) :
      2 ≤ hdeg (inside E (insert x J)) x :=
    le_hdeg_of_rem (d.wf.mono (inside_subset ..)) (a.fail d.blocked) a.1.rem_side
  by_cases xc : x ∈ C
  · have xr := d.forbid x poss xc
    have up := xr.symm ▸ d.dr
    have e : ({x,w} : Finset V) ∈ E := by rw [xr,pair_comm]; exact d.wr
    have extra (J : Finset V) (wj : w ∈ J) : 0 < hdeg (inside E (insert x J)) x :=
      hdeg_pos_iff.mpr (mem_verts.mpr ⟨_,mem_inside.mpr ⟨e,
        pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem wj)⟩,mem_insert_self ..⟩)
    have wx : w ≠ x := fun eq => d.wc (eq.symm ▸ xc)
    rcases l.2 with m|m
    · have wa := (mem_insert.mp m.1).resolve_left wx
      have dir : Directed E w C x B A := ⟨l.1.symm,.inr ⟨wa,m.2⟩⟩
      have := lo _ _ dir
      have := extra A wa
      exact .inr ⟨dir,by omega⟩
    · have wb := (mem_insert.mp m.1).resolve_left wx
      have dir : Directed E w C x A B := ⟨l.1,.inr ⟨wb,m.2⟩⟩
      have := lo _ _ dir
      have := extra B wb
      exact .inl ⟨dir,by omega⟩
  have off (J : Finset V) (j : C ⊆ insert x J) : C ⊆ J :=
    fun v hv => (mem_insert.mp (j hv)).resolve_left (fun eq => xc (eq ▸ hv))
  by_cases xw : x = w
  · have up : hdeg E x ≤ 4 := by rw [xw]; exact d.dw (xw ▸ poss)
    rcases l.2 with m|m
    · have dir : Directed E w C x A B := ⟨l.1,.inl ⟨m.1,off _ m.2⟩⟩
      have := lo _ _ dir
      have := le_hdeg_of_rem (d.wf.mono (inside_subset ..)) (d.blocked.right l.1 m.2) l.1.symm.rem_side
      exact .inl ⟨dir,by omega⟩
    · have dir : Directed E w C x B A := ⟨l.1.symm,.inl ⟨m.1,off _ m.2⟩⟩
      have := lo _ _ dir
      have := le_hdeg_of_rem (d.wf.mono (inside_subset ..)) (d.blocked.right l.1.symm m.2) l.1.rem_side
      exact .inr ⟨dir,by omega⟩
  have a := l.both xc xw
  have b := l.flip.both xc xw
  have := lo _ _ a
  have := lo _ _ b
  by_cases eq : hdeg (inside E (insert x A)) x = 2
  · exact .inl ⟨a,eq⟩
  exact .inr ⟨b,by omega⟩

def Primary (E : Finset (Finset V)) (w : V) (C : Finset V) (x : V) (A B : Finset V) : Prop :=
  Directed E w C x A B ∧ hdeg (inside E (insert x A)) x = 2 ∧
    ∀ i J K, Legal E w C i J K → scost E A B ≤ scost E J K

def Best (E : Finset (Finset V)) (w : V) (C : Finset V) (fee : Finset V → ℕ)
    (x : V) (A B : Finset V) : Prop :=
  Primary E w C x A B ∧ ∀ i J K, Primary E w C i J K →
    fee (insert x A) + fee B ≤ fee (insert i J) + fee K

theorem Data.best (d : Data E w r C) (fee : Finset V → ℕ) :
    ∃ x A B, Best E w C fee x A B := by
  classical
  let P n := ∃ x A B, Legal E w C x A B ∧ scost E A B = n
  have p : ∃ n, P n := by
    obtain ⟨x,A,B,l⟩ := d.seed
    exact ⟨_,x,A,B,l,rfl⟩
  obtain ⟨x,A,B,l,e⟩ := Nat.find_spec p
  have min : ∀ i J K, Legal E w C i J K → scost E A B ≤ scost E J K :=
    fun i J K h => e.le.trans (Nat.find_min' p ⟨i,J,K,h,rfl⟩)
  let Q n := ∃ i J K, Primary E w C i J K ∧ fee (insert i J) + fee K = n
  have q : ∃ n, Q n := by
    rcases d.side l with ⟨dir,t⟩|⟨dir,t⟩
    · exact ⟨_,x,A,B,⟨dir,t,min⟩,rfl⟩
    exact ⟨_,x,B,A,⟨dir,t,by rw [scost_comm]; exact min⟩,rfl⟩
  obtain ⟨i,J,K,h,eq⟩ := Nat.find_spec q
  exact ⟨i,J,K,h,fun j S T g => eq.le.trans (Nat.find_min' q ⟨j,S,T,g,rfl⟩)⟩
end BK9.F.Walk

end

/-! ## Family -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {x y w r : V} {A B C : Finset V} {fee : Finset V → ℕ}

def Free (E : Finset (Finset V)) (w : V) (C : Finset V) (fee : Finset V → ℕ) (x : V) : Prop :=
  x ≠ w ∧ x ∉ C ∧ hdeg E x ≤ 4 ∧ ∀ S, x ∉ S → fee (insert x S) = fee S

def Ready (E : Finset (Finset V)) (w : V) (C : Finset V) (fee : Finset V → ℕ)
    (x : V) (A B : Finset V) : Prop := Best E w C fee x A B ∧ Free E w C fee x

def Unpaired (E : Finset (Finset V)) (w : V) (C : Finset V) (fee : Finset V → ℕ) : Prop :=
  ∀ i J K, Best E w C fee i J K → Separated E (Free E w C fee) w i J

theorem Best.tight (b : Best E w C fee x A B) (d : Data E w r C) : Tight E x A :=
  (tight_of_min (Legal E w C) d.wf b.1.1.1 (b.1.1.fail d.blocked)
    (fun _ u s => (b.1.1.shift u s).legal) b.1.2.2 b.1.2.1).1

theorem Best.move (b : Best E w C fee x A B) (d : Data E w r C) (ym : y ∈ smark E x A) :
    Best E w C fee y ((insert x A).erase y) B := by
  obtain ⟨t,h⟩ := tight_of_min (Legal E w C) d.wf b.1.1.1 (b.1.1.fail d.blocked)
    (fun _ u s => (b.1.1.shift u s).legal) b.1.2.2 b.1.2.1
  obtain ⟨s,e⟩ := h _ ym
  refine ⟨⟨b.1.1.shift (smark_subset ym) s.1,?_,?_⟩,?_⟩
  · rw [insert_erase (smark_subset ym)]
    exact markOf_hdeg t.wf t.fail t.small ym
  · rw [e]; exact b.1.2.2
  rw [insert_erase (smark_subset ym)]
  exact b.2

theorem Best.turn (b : Best E w C fee x A B) (d : Data E w r C)
    (u : Free E w C fee x) : Ready E w C fee x B A := by
  obtain ⟨xw,xc,dx,ev⟩ := u
  have s := b.1.1.legal
  have dir := s.flip.both xc xw
  have lo := le_hdeg_of_rem (d.wf.mono (inside_subset ..)) (dir.fail d.blocked) s.1.symm.rem_side
  have le := s.1.side_add_le d.wf
  have two := b.1.2.1
  refine ⟨⟨⟨dir,by omega,?_⟩,?_⟩,xw,xc,dx,ev⟩
  · rw [scost_comm]; exact b.1.2.2
  intro i J K h
  have a := b.2 i J K h
  rw [ev _ s.1.notMem_left] at a
  rw [ev _ s.1.notMem_right,add_comm]
  exact a

theorem Data.family (d : Data E w r C) (u : Unpaired E w C fee) :
    Family E (Free E w C fee) (Ready E w C fee) w := by
  refine ⟨fun _ _ _ l => ⟨l.1.1.1.1,l.1.tight d,l.2⟩,fun v => v.1 rfl,?_,?_⟩
  · intro i J K l nw a am b bm ab e
    exact (u i J K l.1 a am b bm ab e).imp
      (fun h => h.resolve_right (fun eq => nw (eq ▸ am)))
      (fun h => h.resolve_right (fun eq => nw (eq ▸ bm)))
  · intro i J K l z zm f
    exact (l.1.move d zm).turn d f

theorem Data.pins (d : Data E w r C) (fee : Finset V → ℕ) :
    Pins E (Free E w C fee) (Ready E w C fee) w r C := by
  refine ⟨d.wf,d.blocked,?_,d.rc,d.wr,fun i u => ⟨u.2.1,u.2.2.1⟩,
    fun i J K l m => d.dw ⟨_,_,(l.1.move d m).1.1.legal⟩,d.dr,d.shades⟩
  intro i B A l wa
  have dir := l.1.1.1
  rcases dir.2 with m|m
  · rcases mem_insert.mp m.1 with eq|wb
    · exact (l.2.1 eq.symm).elim
    exact (disjoint_left.mp dir.1.2.2.1 wb wa).elim
  exact fun v hv => (mem_insert.mp (m.2 hv)).resolve_left (fun eq => l.2.2.1 (eq ▸ hv))

theorem Data.clear (d : Data E w r C) (fee : Finset V → ℕ) : Clear E (Ready E w C fee) C r :=
  fun _ _ _ l _ hm => d.forbid _ ⟨_,_,(l.1.move d hm).1.1.legal⟩

theorem Data.twin (d : Data E w r C) (u : Unpaired E w C fee) :
    ∃ h A B z y q t, Twin E (Free E w C fee) (Ready E w C fee) h A B z y q t := by
  obtain ⟨i,J,K,b⟩ := d.best fee
  obtain ⟨p,pm,_,_,f,_⟩ := start (b.tight d) (u _ _ _ b)
  have fam := d.family u
  exact fam.twin (fam.run (d.pins fee) (fun x A B l => u x A B l.1)
    ⟨_,_,_,(b.move d pm).turn d f⟩)
end BK9.F.Walk

end

/-! ## Output -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {x y w r : V} {A B C : Finset V} {fee : Finset V → ℕ}

/-- A usable omission avoids every special position. -/
def Usable (E : Finset (Finset V)) (w r : V) (C : Finset V) (x : V) : Prop :=
  Possible E w C x ∧ x ∉ C ∧ x ≠ w ∧ x ≠ r

def Output (E : Finset (Finset V)) (w r : V) (C : Finset V) : Prop :=
  (∃ Q, Q.card = 5 ∧ OClique E Q ∧ ∀ v ∈ Q, Usable E w r C v) ∨
    ∃ h z y q t, K5Minus E h z y q t ∧ ({q,t} : Finset V) ∉ E ∧
      ∀ v ∈ ({h,z,y,q,t} : Finset V), Usable E w r C v

theorem Data.center (d : Data E w r C) (a : Ready E w C fee x A B) :
    Usable E w r C x ∧ Low E x := by
  obtain ⟨best,ne,off,cap,_⟩ := a
  have l := best.1.1.legal
  have lo := le_hdeg_of_rem (d.wf.mono (inside_subset ..))
    ((l.flip.both off ne).fail d.blocked) l.1.symm.rem_side
  have le := l.1.side_add_le d.wf
  have two := best.1.2.1
  exact ⟨⟨⟨_,_,l⟩,off,ne,fun eq => off (eq.symm ▸ d.rc)⟩,l.1.rem,by omega⟩

theorem Data.tip (d : Data E w r C) (u : Unpaired E w C fee)
    {h z q t : V} (a : Twin E (Free E w C fee) (Ready E w C fee) h A B z y q t) :
    Usable E w r C q ∧ Rem E 4 q ∧ (({q,t} : Finset V) ∉ E → hdeg E q = 5) := by
  have f := d.family u
  have p := d.pins fee
  obtain ⟨s,ta,_⟩ := f.basic _ _ _ a.state
  have qm := (mem_erase.mp (ta.nbr s.notMem_left a.qa a.hq)).2
  have l := (a.state.1.move d qm).1.1.legal
  have poss : Possible E w C q := ⟨_,_,l⟩
  have nw : q ≠ w := by
    intro eq
    exact (a.tip f p (d.clear fee) (by rw [eq]; exact d.dw (eq ▸ poss))).1 eq
  have nr := a.not_r f p
  refine ⟨⟨poss,fun i => nr (d.forbid _ poss i),nw,nr⟩,l.1.rem,?_⟩
  intro ne
  have lo : ¬ hdeg E q ≤ 4 := fun h => ne (a.tip f p (d.clear fee) h).2
  have := d.cap _ poss
  omega

/-- Restricted walk theorem of C073 §§2–4, at a fixed singleton class X.
The trade argument needed to obtain Unpaired is a separate hypothesis. -/
theorem restricted (d : Data E w r C) (u : Unpaired E w C fee) : Output E w r C := by
  obtain ⟨h,A,B,z,y,q,t,a⟩ := d.twin u
  have f := d.family u
  obtain ⟨s,ta,_⟩ := f.basic _ _ _ a.state
  have tb := (f.basic _ _ _ (f.flip a.state)).2.1
  obtain ⟨hu,hl⟩ := d.center a.state
  obtain ⟨zu,zl⟩ := d.center (f.switch _ _ _ a.state _
    (mem_erase.mp (ta.nbr s.notMem_left a.za a.hz)).2 a.uz)
  obtain ⟨yu,yl⟩ := d.center (f.switch _ _ _ (f.flip a.state) _
    (mem_erase.mp (tb.nbr s.notMem_right a.yb a.hy)).2 a.uy)
  obtain ⟨qu,qr,qd⟩ := d.tip u a
  obtain ⟨tu,tr,td⟩ := d.tip u (a.symm f)
  have hz : h ≠ z := fun eq => s.notMem_left (eq.symm ▸ a.za)
  have hq : h ≠ q := fun eq => s.notMem_left (eq.symm ▸ a.qa)
  have hy : h ≠ y := fun eq => s.notMem_right (eq.symm ▸ a.yb)
  have ht : h ≠ t := fun eq => s.notMem_right (eq.symm ▸ a.tb)
  have across : ∀ i ∈ A, ∀ j ∈ B, i ≠ j :=
    fun _ i _ j eq => disjoint_left.mp s.2.2.1 i (eq.symm ▸ j)
  have qt := across _ a.qa _ a.tb
  have all : ∀ v ∈ ({h,z,y,q,t} : Finset V), Usable E w r C v := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
  by_cases e : ({q,t} : Finset V) ∈ E
  · refine .inl ⟨_,?_,?_,all⟩
    · simp [hz,hq,hy,ht,across _ a.za _ a.yb,across _ a.za _ a.tb,
        (across _ a.qa _ a.yb).symm,a.qz.symm,a.ty.symm,qt]
    · intro i hi j hj ij
      simp only [mem_insert,mem_singleton] at hi hj
      have := a.hz
      have := a.hy
      have := a.hq
      have := a.ht
      have := a.zy
      have := a.zq
      have := a.zt
      have := a.yq
      have := a.yt
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
        first | contradiction | assumption | (rwa [pair_comm])
  exact .inr ⟨h,z,y,q,t,⟨hl,zl,yl,qr,qd e,tr,td (by rwa [pair_comm]),qt,
    a.hz,a.hy,a.zy,a.hq,a.zq,a.yq,a.ht,a.zt,a.yt⟩,e,all⟩
end BK9.F.Walk

end

/-! ## Pair -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E P J : Finset (Finset V)}
  {x y w r p q t : V} {A B C : Finset V} {fee : Finset V → ℕ}

theorem Tight.lift (a : Tight E x A) (eq : inside E (insert x A) = inside P (insert x A)) :
    Tight P x A := by
  obtain ⟨h,i,j,k⟩ := a
  unfold smark at k
  rw [eq] at h i j k
  exact ⟨h,i,j,k⟩

/-- When two traded positions close the retained paths of the same mark,
the two other neighbours must coincide. -/
theorem pair_close (a : Tight P x A) (pm : p ∈ smark P x A) (qm : q ∈ smark P x A)
    (pq : p ≠ q) (tx : t ∉ insert x A)
    (epq : ({p,q} : Finset V) ∈ P) (etp : ({t,p} : Finset V) ∈ P) (etq : ({t,q} : Finset V) ∈ P)
    (s : Tight P t ((insert x A).erase p)) (u : Tight P t ((insert x A).erase q)) :
    ∃ v ∈ smark P x A, ({p,v} : Finset V) ∈ P ∧ ({q,v} : Finset V) ∈ P ∧
      ({t,v} : Finset V) ∈ P := by
  have contact (i j : V) (im : i ∈ smark P x A) (jm : j ∈ smark P x A)
      (ji : j ≠ i) (tj : ({t,j} : Finset V) ∈ P) (new : Tight P t ((insert x A).erase i)) :
      Sees P i ((insert x A).erase i) t := by
    have tn : t ∉ (insert x A).erase i := fun h => tx (mem_erase.mp h).2
    have jn := mem_erase.mpr ⟨ji,smark_subset jm⟩
    refine hit (a.shift im) new (notMem_erase _ _) ((a.shift im).path_closed (notMem_erase _ _))
      (mem_erase.mp (new.nbr tn jn tj)).2 ?_
    rw [path,smark_move_eq (smark_subset im)]
    exact mem_erase.mpr ⟨ji,jm⟩
  have cp := contact _ _ pm qm pq.symm etq s
  have cq := contact _ _ qm pm pq etp u
  obtain ⟨i,iq,ip,im,pi,-⟩ := a.partner pm epq (smark_subset qm)
  obtain ⟨j,jp,jq,jm,qj,-⟩ := a.partner qm (by rwa [pair_comm]) (smark_subset pm)
  have ti := cp _ (mem_erase.mpr ⟨ip,smark_subset im⟩) pi
  have tj := cq _ (mem_erase.mpr ⟨jq,smark_subset jm⟩) qj
  obtain ⟨k,_,_,_,_,all⟩ := s.partner s.hole etq
    (mem_insert_of_mem (mem_erase.mpr ⟨pq.symm,smark_subset qm⟩))
  have ik := (all i ti (mem_insert_of_mem (mem_erase.mpr ⟨ip,smark_subset im⟩))).resolve_left iq
  have jk := (all j tj (mem_insert_of_mem (mem_erase.mpr ⟨jp,smark_subset jm⟩))).resolve_left jq
  exact ⟨i,im,pi,by rwa [ik,jk.symm],ti⟩

def Denied (E : Finset (Finset V)) (w : V) (C : Finset V) (fee : Finset V → ℕ) (v : V) : Prop :=
  ¬ (Free E w C fee v ∨ v = w)

end BK9.F.Walk

end

/-! ## Shades -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E P : Finset (Finset V)}
  {x y w r : V} {A B C X : Finset V} {fee : Finset V → ℕ}

/-- In the five-colour problem on P, including with an edge deletion,
C has to stay in the first two shades. A deleted vertex can take 0. -/
def Shaded (P : Finset (Finset V)) (C : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < 5) ∧ (∀ v ∈ C, c v < 2) ∧
    ∀ e ∈ P, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

def dropX (P : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  P.filter fun e => Disjoint e X

theorem drop_sub : dropX P X ⊆ P := filter_subset ..

theorem outside (u : x ∈ verts (dropX P X)) : x ∉ X := by
  obtain ⟨_,i,h⟩ := mem_verts.mp u
  exact disjoint_left.mp (mem_filter.mp i).2 h

theorem drop_full (S : Finset V) (h : S ⊆ verts (dropX P X)) :
    inside (dropX P X) S = inside P S := by
  ext e
  simp only [mem_inside,dropX,mem_filter]
  exact ⟨fun i => ⟨i.1.1,i.2⟩,fun i => ⟨⟨i.1,disjoint_left.mpr
    (fun _ he => outside (h (i.2 he)))⟩,i.2⟩⟩

theorem combine (allow : ∀ e ∈ P, ¬ e ⊆ X) (cx : Disjoint C X)
    (all : ∀ e ∈ P, Disjoint e X → e ∈ E)
    (cover : ∀ e ∈ E, e ⊆ A ∪ B)
    (dis : Disjoint A B) (ac : Disjoint A C) (ax : Disjoint A X) (bx : Disjoint B X)
    (ca : HCol (inside E A) 2) (cb : HCol (inside E B) 2) : Shaded P C := by
  obtain ⟨a,da,ga⟩ := ca
  obtain ⟨b,db,gb⟩ := cb
  let c v := if v ∈ X then 4 else if v ∈ A then a v + 2 else b v
  have low (v) (m : v ∉ X) : c v < 4 := by
    have := da v
    have := db v
    simp only [c,m,ite_false]
    split <;> omega
  have left (v) (m : v ∈ A) : c v = a v + 2 := by simp [c,disjoint_left.mp ax m,m]
  have right (v) (m : v ∈ B) : c v = b v := by
    simp [c,disjoint_left.mp bx m,disjoint_right.mp dis m]
  refine ⟨c,?_,fun v m => by simp [c,disjoint_right.mp ac m,disjoint_left.mp cx m,db v],?_⟩
  · intro v
    by_cases h : v ∈ X
    · simp [c,h]
    exact (low v h).trans (by decide)
  · intro e he
    by_cases ex : Disjoint e X
    · have ee := all e he ex
      by_cases ea : e ⊆ A
      · obtain ⟨u,hu,v,hv,ne⟩ := ga _ (mem_inside.mpr ⟨ee,ea⟩)
        exact ⟨u,hu,v,hv,by rw [left _ (ea hu),left _ (ea hv)]; omega⟩
      by_cases eb : e ⊆ B
      · obtain ⟨u,hu,v,hv,ne⟩ := gb _ (mem_inside.mpr ⟨ee,eb⟩)
        exact ⟨u,hu,v,hv,by rwa [right _ (eb hu),right _ (eb hv)]⟩
      obtain ⟨u,hu,nu⟩ := not_subset.mp ea
      obtain ⟨v,hv,nv⟩ := not_subset.mp eb
      refine ⟨u,hu,v,hv,?_⟩
      rw [left v ((mem_union.mp (cover e ee hv)).resolve_right nv),
        right u ((mem_union.mp (cover e ee hu)).resolve_left nu)]
      have := db u
      omega
    obtain ⟨u,hu,ux⟩ := not_disjoint_iff.mp ex
    obtain ⟨v,hv,vx⟩ := not_subset.mp (allow e he)
    exact ⟨u,hu,v,hv,by rw [show c u = 4 by simp [c,ux]]; exact (low v vx).ne'⟩

theorem combine_split (allow : ∀ e ∈ P, ¬ e ⊆ X) (cx : Disjoint C X)
    (s : Split (dropX P X) x A B) (ac : Disjoint A C)
    (F : Finset (Finset V)) (sub : F ⊆ P)
    (free : ∀ e ∈ F, Disjoint e X → x ∉ e) : Shaded F C := by
  have ax : ∀ v ∈ A ∪ B, v ∉ X := by
    rw [s.2.1]
    exact fun v hv => outside (mem_erase.mp hv).2
  let J := del (dropX P X) x
  have all : ∀ e ∈ F, Disjoint e X → e ∈ J :=
    fun e he dis => mem_del.mpr ⟨mem_filter.mpr ⟨sub he,dis⟩,free e he dis⟩
  refine combine (fun e he => allow e (sub he)) cx all (A := A) (B := B) ?_ s.2.2.1 ac
    (disjoint_left.mpr fun v m => ax v (mem_union_left _ m))
    (disjoint_left.mpr fun v m => ax v (mem_union_right _ m))
    (s.2.2.2.1.mono ?_) (s.2.2.2.2.mono ?_)
  · intro e he v hv
    rw [s.2.1]
    exact mem_erase.mpr ⟨fun h => (mem_del.mp he).2 (h ▸ hv),subset_verts (mem_del.mp he).1 hv⟩
  all_goals
    intro e he
    exact mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1,(mem_inside.mp he).2⟩
end BK9.F.Walk

end

/-! ## Projection -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)}
  {x w r : V} {C X : Finset V} {fee : Finset V → ℕ}

/-- Five-colour conditions before selecting the singleton palette.
The positions in C include r, but exclude the optional ignored contact. -/
structure Exterior (P : Finset (Finset V)) (w r : V) (C : Finset V) : Prop where
  wf : WF P
  fail : ¬ Shaded P C
  cap : ∀ i, Shaded (del P i) C → hdeg P i ≤ 6
  forbid : ∀ i, Shaded (del P i) C → i ∈ C → i = r
  rc : r ∈ C
  wc : w ∉ C
  wr : ({w,r} : Finset V) ∈ P
  dw : hdeg P w ≤ 5
  dr : hdeg P r ≤ 3
  shades : ∃ c : V → ℕ, (∀ i, c i < 2) ∧
    ∀ i j, ({r,i} : Finset V) ∈ P → ({r,j} : Finset V) ∈ P → ({i,j} : Finset V) ∈ P → c i ≠ c j

structure Palette (P : Finset (Finset V)) (w : V) (C X : Finset V) : Prop where
  allow : ∀ e ∈ P, ¬ e ⊆ X
  cx : Disjoint C X
  wx : w ∉ X
  seed : ∃ x, Possible (dropX P X) w (C ∩ verts (dropX P X)) x

theorem Palette.orient (_p : Palette P w C X)
    (s : Possible (dropX P X) w (C ∩ verts (dropX P X)) x) :
    ∃ A B, Split (dropX P X) x A B ∧ Disjoint A C := by
  obtain ⟨A,B,l,h⟩ := s
  have ac (J K : Finset V) (sp : Split (dropX P X) x J K)
      (m : C ∩ verts (dropX P X) ⊆ insert x K) : Disjoint J C := by
    rw [disjoint_left]
    intro v vj vc
    have vv : v ∈ verts (dropX P X) := by rw [← sp.insert_union]; simp [vj]
    exact disjoint_left.mp sp.2.2.1 vj ((mem_insert.mp (m (mem_inter.mpr ⟨vc,vv⟩))).resolve_left
      (fun e => sp.notMem_left (e ▸ vj)))
  rcases h with h|h
  · exact ⟨A,B,l,ac _ _ l h.2⟩
  exact ⟨B,A,l.symm,ac _ _ l.symm h.2⟩

theorem Palette.shaded (p : Palette P w C X)
    (s : Possible (dropX P X) w (C ∩ verts (dropX P X)) x) : Shaded (del P x) C := by
  obtain ⟨A,B,sp,ac⟩ := p.orient s
  exact combine_split p.allow p.cx sp ac _ (fun _ h => (mem_del.mp h).1)
    (fun _ h _ => (mem_del.mp h).2)

theorem Palette.loss (p : Palette P w C X) (e : Exterior P w r C)
    (s : Possible (dropX P X) w (C ∩ verts (dropX P X)) x) (xc : x ∉ C) :
    hdeg (dropX P X) x < hdeg P x := by
  obtain ⟨A,B,sp,ac⟩ := p.orient s
  have used : ∃ g ∈ P, g ⊆ insert x X := by
    by_contra! none
    have ax : ∀ v ∈ A ∪ B, v ∉ insert x X := by
      rw [sp.2.1]
      intro v hv
      exact fun h => (mem_insert.mp h).elim (mem_erase.mp hv).1 (outside (mem_erase.mp hv).2)
    apply e.fail
    have all : ∀ g ∈ P, Disjoint g (insert x X) → g ∈ del (dropX P X) x := by
      intro g hg dis
      obtain ⟨off,dx⟩ := disjoint_insert_right.mp dis
      exact mem_del.mpr ⟨mem_filter.mpr ⟨hg,dx⟩,off⟩
    refine combine none (disjoint_insert_right.mpr ⟨xc,p.cx⟩) all (A := A) (B := B) ?_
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
  obtain ⟨u,hu,un⟩ := not_subset.mp (p.allow _ hg)
  have xg : x ∈ g := ((mem_insert.mp (gx hu)).resolve_right un) ▸ hu
  let v := pick x g
  obtain ⟨hv,vx⟩ := pick_spec (e.wf _ hg) xg
  have sub : (dropX P X).filter (fun g => x ∈ g) ⊆ P.filter (fun g => x ∈ g) :=
    filter_subset_filter _ drop_sub
  refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨g,mem_filter.mpr ⟨hg,xg⟩,?_⟩)
  exact fun i => disjoint_left.mp (mem_filter.mp (mem_filter.mp i).1).2 hv
    ((mem_insert.mp (gx hv)).resolve_left vx)

theorem Palette.data (p : Palette P w C X) (e : Exterior P w r C) :
    Data (dropX P X) w r (C ∩ verts (dropX P X)) := by
  have wr : ({w,r} : Finset V) ∈ dropX P X := mem_filter.mpr ⟨e.wr,by
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨p.wx,disjoint_left.mp p.cx e.rc⟩⟩
  obtain ⟨c,b,good⟩ := e.shades
  refine ⟨e.wf.mono drop_sub,?_,p.seed,?_,fun i s m => e.forbid i (p.shaded s) (mem_inter.mp m).1,
    mem_inter.mpr ⟨e.rc,mem_verts.mpr ⟨_,wr,by simp⟩⟩,fun m => e.wc (mem_inter.mp m).1,wr,?_,
    (hdeg_mono drop_sub _).trans e.dr,c,b,fun i j a a' k => good i j (drop_sub a) (drop_sub a') (drop_sub k)⟩
  · intro A B eq dis sub ca cb
    have v : ∀ i ∈ A ∪ B, i ∈ verts (dropX P X) := by rw [eq]; exact fun _ h => h
    apply e.fail
    exact combine p.allow p.cx (fun _ h dx => mem_filter.mpr ⟨h,dx⟩)
      (fun _ m => by rw [eq]; exact subset_verts m) dis
      (disjoint_left.mpr fun i m c' => disjoint_left.mp dis m
        (sub (mem_inter.mpr ⟨c',v i (mem_union_left _ m)⟩)))
      (disjoint_left.mpr fun i m => outside (v i (mem_union_left _ m)))
      (disjoint_left.mpr fun i m => outside (v i (mem_union_right _ m))) ca cb
  · intro i s
    by_cases m : i ∈ C
    · rw [e.forbid i (p.shaded s) m]
      exact (hdeg_mono drop_sub _).trans (by have := e.dr; omega)
    have := p.loss e s m
    have := e.cap i (p.shaded s)
    omega
  · intro s
    have := p.loss e s e.wc
    have := e.dw
    omega
end BK9.F.Walk

end

/-! ## Permute -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {C T : Finset V}
  {i j e x y : V}

def Rain (T : Finset V) (e : V) (d : ℕ) (f : V → ℕ) : Prop :=
  (∀ v ∈ T, 2 ≤ f v ∧ f v < 5) ∧ Set.InjOn f ↑T ∧ f e ≠ d

theorem permute (n : T.card = 3) (ei : e ∈ T) (it : i ∈ T) (jt : j ∈ T)
    (ij : i ≠ j) (d : ℕ) :
    ∃ f g, Rain T e d f ∧ Rain T e d g ∧ f i ≠ g i ∧ ∀ v, v ≠ i → v ≠ j → f v = g v := by
  obtain ⟨k,kt,km⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset V).card < T.card by simp [ij,n])
  simp only [mem_insert,mem_singleton,not_or] at km
  obtain ⟨ki,kj⟩ := km
  have eq := eq_of_subset_of_card_le (insert_subset it (pair_subset_of_mem jt kt))
    (by simp [n,ij,(Ne.symm ki),(Ne.symm kj)])
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,cond⟩ :
      ∃ a b c : ℕ, (2 ≤ a ∧ a < 5) ∧ (2 ≤ b ∧ b < 5) ∧ (2 ≤ c ∧ c < 5) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ((e = k → c ≠ d) ∧ (e ≠ k → a ≠ d ∧ b ≠ d)) := by
    by_cases ek : e = k
    · by_cases h : d = 4
      · exact ⟨2,4,3,by simp [h,ek]⟩
      exact ⟨2,3,4,by simp [ek,Ne.symm h]⟩
    by_cases h : d = 2
    · exact ⟨3,4,2,by simp [h,ek]⟩
    by_cases m : d = 3
    · exact ⟨2,4,3,by simp [m,ek]⟩
    exact ⟨2,3,4,by simp [ek,Ne.symm h,Ne.symm m]⟩
  let F (u v : ℕ) (z : V) := if z = i then u else if z = j then v else c
  have rainbow (u v : ℕ) (hu : 2 ≤ u ∧ u < 5) (hv : 2 ≤ v ∧ v < 5)
      (uv : u ≠ v) (uc : u ≠ c) (vc : v ≠ c) (avoid : e ≠ k → u ≠ d ∧ v ≠ d) :
      Rain T e d (F u v) := by
    rw [← eq] at ei ⊢
    simp only [mem_insert,mem_singleton] at ei
    refine ⟨?_,?_,?_⟩
    · intro z _
      unfold F
      split_ifs <;> assumption
    · intro p hp q hq
      simp only [mem_coe,mem_insert,mem_singleton] at hp hq
      rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
        simp_all only [F,ite_true,ite_false] <;> grind
    rcases ei with rfl|rfl|rfl
    · simpa [F] using (avoid (Ne.symm ki)).1
    · simpa [F,ij.symm] using (avoid (Ne.symm kj)).2
    · simpa [F,ki,kj] using cond.1 rfl
  refine ⟨F a b,F b a,rainbow _ _ ha hb ab ac bc cond.2,
    rainbow _ _ hb ha ab.symm bc ac (fun h => (cond.2 h).symm),by simp [F,ab],?_⟩
  intro v vi vj
  simp [F,vi,vj]

/-- A low hole cannot tolerate a change in exactly one supplier. -/
theorem fixed (wf : WF L) (fail : ¬ HCol L 5) (low : hdeg L y ≤ 5)
    {f g : V → ℕ} (df : ∀ v, f v < 5) (dg : ∀ v, g v < 5)
    (cf : ∀ a ∈ del L y, ∃ u ∈ a, ∃ v ∈ a, f u ≠ f v)
    (cg : ∀ a ∈ del L y, ∃ u ∈ a, ∃ v ∈ a, g u ≠ g v)
    (yi : ({y,i} : Finset V) ∈ L)
    (same : ∀ a ∈ L, y ∈ a → a ≠ {y,i} → ∀ v ∈ a, f v = g v) : f i = g i := by
  let S := L.filter (fun a => y ∈ a)
  have use (c : V → ℕ) (dc : ∀ v, c v < 5)
      (cc : ∀ a ∈ del L y, ∃ u ∈ a, ∃ v ∈ a, c u ≠ c v) :
      range 5 ⊆ S.image (fun a => c (pick y a)) := by
    intro d hd
    by_contra no
    refine fail (hcol_of_free dc cc (mem_range.mp hd) ?_)
    intro a ha hy
    obtain ⟨u,v⟩ := pick_spec (wf _ ha) hy
    exact ⟨_,u,v,fun eq => no (mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,hy⟩,eq⟩)⟩
  have h := card_le_card (use f df cf)
  rw [card_range] at h
  have inj := card_image_iff.mp (le_antisymm card_image_le (low.trans h))
  have py : pick y {y,i} = i := by
    obtain ⟨a,b⟩ := pick_spec (wf _ yi) (mem_insert_self ..)
    exact mem_singleton.mp ((mem_insert.mp a).resolve_left b)
  have sy : ({y,i} : Finset V) ∈ S := mem_filter.mpr ⟨yi,mem_insert_self ..⟩
  obtain ⟨a,ha,eq⟩ := mem_image.mp (use g dg cg (mem_range.mpr (df i)))
  by_cases e : a = {y,i}
  · subst a
    simpa [py] using eq.symm
  obtain ⟨al,ya⟩ := mem_filter.mp ha
  exact (e (inj ha sy (by
    change f (pick y a) = f (pick y {y,i})
    rw [py,same a al ya e _ (pick_spec (wf _ al) ya).1,eq]))).elim
end BK9.F.Walk

end

/-! ## Restore -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {C T : Finset V}
  {i j e x y r : V}

/-- Only the distinguished member e may have one unpinned external contact x. -/
structure Links (L : Finset (Finset V)) (T C : Finset V) (e x : V) : Prop where
  size : T.card = 3
  mem : e ∈ T
  pair : ∀ v ∈ T, ∀ a ∈ L, v ∈ a → a.card = 2
  pin : ∀ v ∈ T, ∀ u ∉ T, ({v,u} : Finset V) ∈ L → u ∈ C ∨ (v = e ∧ u = x)

def put (T : Finset V) (c f : V → ℕ) (v : V) : ℕ := if v ∈ T then f v else c v

theorem Links.restore (a : Links L T C e x) {c f : V → ℕ} (dc : ∀ v, c v < 5)
    (cc : ∀ v ∈ C, c v < 2)
    (ext : ∀ g ∈ dropX L T, ∃ u ∈ g, ∃ v ∈ g, c u ≠ c v)
    (rain : Rain T e (c x) f) :
    (∀ v, put T c f v < 5) ∧
    ∀ g ∈ L, ∃ u ∈ g, ∃ v ∈ g, put T c f u ≠ put T c f v := by
  constructor
  · intro v
    unfold put
    split
    · exact (rain.1 v ‹_›).2
    · exact dc v
  intro g hg
  by_cases dis : Disjoint g T
  · obtain ⟨u,um,v,vm,ne⟩ := ext _ (mem_filter.mpr ⟨hg,dis⟩)
    exact ⟨u,um,v,vm,by simpa [put,disjoint_left.mp dis um,disjoint_left.mp dis vm]⟩
  obtain ⟨v,vg,vt⟩ := not_disjoint_iff.mp dis
  obtain ⟨u,uv,rfl⟩ := eq_pair_of_card_two (a.pair v vt _ hg vg) vg
  refine ⟨v,by simp,u,by simp,?_⟩
  by_cases ut : u ∈ T
  · simp only [put,ut,vt,ite_true]
    exact fun eq => uv (rain.2.1 ut vt eq.symm)
  simp only [put,ut,vt,ite_true,ite_false]
  rcases a.pin v vt u ut hg with m|⟨rfl,rfl⟩
  · exact (lt_of_lt_of_le (cc u m) (rain.1 v vt).1).ne'
  exact rain.2.2

theorem Links.col (a : Links L T C e x) (c : Shaded (dropX L T) C) : HCol L 5 := by
  obtain ⟨c,dc,cc,ext⟩ := c
  obtain ⟨i,it,ie⟩ := exists_mem_ne (by rw [a.size]; decide : 1 < T.card) e
  obtain ⟨f,_,rain,_⟩ := permute a.size a.mem it a.mem ie (c x)
  exact ⟨_,a.restore dc cc ext rain⟩

theorem Links.del (a : Links L T C e x) (y : V) : Links (Hyper.del L y) T C e x :=
  ⟨a.size,a.mem,fun v m g h => a.pair v m g (mem_del.mp h).1,
    fun v m u n h => a.pin v m u n (mem_del.mp h).1⟩

theorem Links.lift (a : Links L T C e x) (c : Shaded (Hyper.del (dropX L T) y) C) :
    Rem L 5 y := by
  apply (a.del y).col
  rwa [show dropX (Hyper.del L y) T = Hyper.del (dropX L T) y by
    ext; simp [dropX,Hyper.del,and_comm,and_left_comm]]

/-- C073 §1. Vary the colour at one supplied position while leaving all
other supplies at a low contact untouched. -/
theorem Links.excludes (a : Links L T C e x) (wf : WF L) (fail : ¬ HCol L 5)
    (low : hdeg L y ≤ 5) (off : y ∉ T) (it : i ∈ T) (jt : j ∈ T)
    (yi : ({y,i} : Finset V) ∈ L) (yj : ({y,j} : Finset V) ∉ L) :
    ¬ Shaded (Hyper.del (dropX L T) y) C := by
  rintro ⟨c,dc,cc,ext⟩
  have eq : dropX (Hyper.del L y) T = Hyper.del (dropX L T) y := by
    ext; simp [dropX,Hyper.del,and_comm,and_left_comm]
  rw [← eq] at ext
  obtain ⟨f,g,rf,rg,ne,same⟩ := permute a.size a.mem it jt (fun h => yj (h ▸ yi)) (c x)
  obtain ⟨df,cf⟩ := (a.del y).restore dc cc ext rf
  obtain ⟨dg,cg⟩ := (a.del y).restore dc cc ext rg
  apply ne
  have fixed' := fixed wf fail low df dg cf cg yi
  simp only [put,it,ite_true] at fixed'
  apply fixed'
  intro b hb yb bn v vb
  by_cases vt : v ∈ T
  · have ve := eq_of_subset_of_card_le (pair_subset_of_mem yb vb)
      (by rw [a.pair v vt _ hb vb]; simp [show y ≠ v from fun h => off (h.symm ▸ vt)])
    rw [ite_eq_left vt,ite_eq_left vt]
    exact same v (fun h => bn (by rw [← ve,h])) (fun h => yj (by rw [← h,ve]; exact hb))
  simp [vt]
end BK9.F.Walk

end

/-! ## Seed -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)}
  {r w : V} {C : Finset V}

theorem supply {S : Finset V} {c : V → ℕ} (d : S.card ≤ 3)
    (all : ∀ a < 2, ∃ u ∈ S, c u = a) :
    ∃ w ∈ S, c w < 2 ∧ ∀ v ∈ S, v ≠ w → c v ≠ c w := by
  by_contra! no
  obtain ⟨a,ha,ea⟩ := all 0 (by decide)
  obtain ⟨b,hb,eb⟩ := all 1 (by decide)
  obtain ⟨u,hu,ua,eu⟩ := no a ha (by omega)
  obtain ⟨v,hv,vb,ev⟩ := no b hb (by omega)
  have sub := insert_subset ha (insert_subset hb (pair_subset_of_mem hu hv))
  have h := (card_le_card sub).trans d
  have ab : a ≠ b := by grind
  have av : a ≠ v := by grind
  have bu : b ≠ u := by grind
  have uv : u ≠ v := by grind
  simp [ab,av,bu,uv,ua.symm,vb.symm] at h

def Start (P : Finset (Finset V)) (C : Finset V) (r : V) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < 5) ∧ (∀ v ∈ C, c v < 2) ∧
    (∀ v, ({r,v} : Finset V) ∈ P → c v < 2) ∧
    ∀ e ∈ del P r, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

theorem Start.move (st : Start P C r) (fail : ¬ Shaded P C)
    (deg : hdeg P r ≤ 3) (pairs : ∀ a ∈ P, r ∈ a → a.card = 2) :
    ∃ w, ({w,r} : Finset V) ∈ P ∧ Shaded (del P w) C := by
  obtain ⟨c,dc,cc,_,good⟩ := st
  let S := (P.filter fun e => r ∈ e).image (pick r)
  have mem (a : Finset V) (i : a ∈ P) (j : r ∈ a) :
      pick r a ∈ S ∧ pick r a ∈ a ∧ pick r a ≠ r :=
    ⟨mem_image_of_mem _ (mem_filter.mpr ⟨i,j⟩),pick_spec (pairs a i j).ge j⟩
  have move (t) (dt : t < 2) (F : Finset (Finset V)) (fp : F ⊆ P)
      (free : ∀ a ∈ F, r ∈ a → c (pick r a) ≠ t) : Shaded F C := by
    refine ⟨Function.update c r t,?_,?_,?_⟩
    · intro v
      by_cases h : v = r
      · rw [h,Function.update_self]; omega
      rw [Function.update_of_ne h]; exact dc v
    · intro v m
      by_cases h : v = r
      · rwa [h,Function.update_self]
      rw [Function.update_of_ne h]; exact cc v m
    intro a i
    by_cases j : r ∈ a
    · obtain ⟨_,p,ne⟩ := mem a (fp i) j
      exact ⟨_,p,r,j,by rw [Function.update_of_ne ne,Function.update_self]; exact free a i j⟩
    obtain ⟨u,hu,v,hv,ne⟩ := good a (mem_del.mpr ⟨fp i,j⟩)
    exact ⟨u,hu,v,hv,by rwa [Function.update_of_ne (fun h : u = r => j (h ▸ hu)),
      Function.update_of_ne (fun h : v = r => j (h ▸ hv))]⟩
  have all : ∀ t < 2, ∃ u ∈ S, c u = t := by
    intro t dt
    by_contra! no
    exact fail (move t dt P (Subset.refl _) (fun a i j => no _ (mem a i j).1))
  obtain ⟨w,hw,lt,unique⟩ := supply (card_image_le.trans deg : S.card ≤ 3) all
  obtain ⟨e,he,eq⟩ := mem_image.mp hw
  obtain ⟨i,j⟩ := mem_filter.mp he
  have mw : w ∈ e := eq ▸ (mem e i j).2.1
  have wr : w ≠ r := eq ▸ (mem e i j).2.2
  have edge := eq_of_subset_of_card_le (pair_subset_of_mem mw j) (by rw [pairs e i j]; simp [wr])
  refine ⟨w,by rwa [edge],move _ lt _ (fun _ h => (mem_del.mp h).1) ?_⟩
  intro a ha ra
  obtain ⟨ap,wa⟩ := mem_del.mp ha
  exact unique _ (mem a ap ra).1 (fun h => wa (h ▸ (mem a ap ra).2.1))

theorem Start.shades (st : Start P C r) (wf : WF P) :
    ∃ c : V → ℕ, (∀ i, c i < 2) ∧
    ∀ i j, ({r,i} : Finset V) ∈ P → ({r,j} : Finset V) ∈ P → ({i,j} : Finset V) ∈ P → c i ≠ c j := by
  obtain ⟨c,_,_,nr,good⟩ := st
  refine ⟨fun v => c v % 2,fun _ => Nat.mod_lt _ (by decide),?_⟩
  intro i j ri rj ij
  dsimp
  rw [Nat.mod_eq_of_lt (nr i ri),Nat.mod_eq_of_lt (nr j rj)]
  have ne (k) (h : ({r,k} : Finset V) ∈ P) : r ≠ k := by
    rintro rfl
    have := wf _ h
    simp at this
  obtain ⟨u,hu,v,hv,n⟩ := good _ (mem_del.mpr ⟨ij,by simp [ne i ri,ne j rj]⟩)
  simp only [mem_insert,mem_singleton] at hu hv
  grind
end BK9.F.Walk

end

/-! ## Exterior -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L P : Finset (Finset V)} {C T : Finset V}
  {e x r w : V}

theorem Exterior.palette (a : Exterior P w r C) (s : Shaded (del P w) C) :
    ∃ X, Palette P w C X := by
  obtain ⟨c,dc,cc,good⟩ := s
  let X := ((verts P).erase w).filter fun v => c v = 4
  have wx : w ∉ X := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have cx : Disjoint C X := disjoint_left.mpr fun v vc m => by
    have := cc v vc
    have := (mem_filter.mp m).2
    omega
  have allow : ∀ g ∈ P, ¬ g ⊆ X := by
    intro g gp sub
    obtain ⟨u,hu,v,hv,ne⟩ := good _ (mem_del.mpr ⟨gp,fun h => wx (sub h)⟩)
    exact ne ((mem_filter.mp (sub hu)).2.trans (mem_filter.mp (sub hv)).2.symm)
  let E := dropX P X
  let R := (verts E).erase w
  let B := R.filter fun v => c v < 2
  let A := R \ B
  have wr : ({w,r} : Finset V) ∈ E := mem_filter.mpr ⟨a.wr,by
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨wx,disjoint_left.mp cx a.rc⟩⟩
  have use (g) (ge : g ∈ E) (gr : g ⊆ R) : g ∈ del P w :=
    mem_del.mpr ⟨drop_sub ge,fun h => (mem_erase.mp (gr h)).1 rfl⟩
  have bound : ∀ v ∈ A, 2 ≤ c v ∧ c v < 4 := by
    intro v va
    obtain ⟨m,n⟩ := mem_sdiff.mp va
    obtain ⟨vw,ve⟩ := mem_erase.mp m
    obtain ⟨g,ge,vg⟩ := mem_verts.mp ve
    have vp := subset_verts (drop_sub ge) vg
    have ne : c v ≠ 4 := fun eq => outside ve (mem_filter.mpr ⟨mem_erase.mpr ⟨vw,vp⟩,eq⟩)
    have lo : ¬ c v < 2 := fun h => n (mem_filter.mpr ⟨m,h⟩)
    have := dc v
    omega
  have sub : B ⊆ R := filter_subset ..
  have ac : HCol (inside E A) 2 := by
    refine ⟨fun v => if v ∈ A then c v - 2 else 0,?_,?_⟩
    · intro v
      dsimp only
      split
      · have := (bound v ‹_›).2; omega
      · decide
    intro g hg
    obtain ⟨ge,ga⟩ := mem_inside.mp hg
    obtain ⟨u,hu,v,hv,ne⟩ := good _ (use g ge (ga.trans sdiff_subset))
    refine ⟨u,hu,v,hv,?_⟩
    simp only [ga hu,ga hv,ite_true]
    have := (bound u (ga hu)).1
    have := (bound v (ga hv)).1
    omega
  have bc : HCol (inside E B) 2 := by
    refine ⟨fun v => c v % 2,fun _ => Nat.mod_lt _ (by decide),?_⟩
    intro g hg
    obtain ⟨ge,gb⟩ := mem_inside.mp hg
    obtain ⟨u,hu,v,hv,ne⟩ := good _ (use g ge (gb.trans sub))
    exact ⟨u,hu,v,hv,by simpa only [Nat.mod_eq_of_lt (mem_filter.mp (gb hu)).2,
                                    Nat.mod_eq_of_lt (mem_filter.mp (gb hv)).2]⟩
  refine ⟨X,allow,cx,wx,w,A,B,⟨mem_verts.mpr ⟨_,wr,mem_insert_self ..⟩,
    sdiff_union_of_subset sub,sdiff_disjoint,ac,bc⟩,.inl ⟨mem_insert_self ..,?_⟩⟩
  intro v hv
  obtain ⟨vc,ve⟩ := mem_inter.mp hv
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => a.wc (eq ▸ vc),ve⟩,cc v vc⟩)

/-- The local hypotheses used from C069, C071 and C072 at the chosen
triangle. P is L with T removed, including all its incident edges. -/
structure Pattern (L : Finset (Finset V)) (T C : Finset V) (e x r : V) : Prop where
  wf : WF L
  fail : ¬ HCol L 5
  cap : ∀ i, Rem L 5 i → hdeg L i ≤ 6
  pins : Links L T C e x
  off : Disjoint C T
  rc : r ∈ C
  contacts : ∀ i ∈ C, i ≠ r → Rem L 5 i → hdeg L i ≤ 5 ∧
    (∃ a ∈ T, ({i,a} : Finset V) ∈ L) ∧ ∃ b ∈ T, ({i,b} : Finset V) ∉ L
  deg : hdeg (dropX L T) r ≤ 3
  ordinary : ∀ g ∈ dropX L T, r ∈ g → g.card = 2
  low : ∀ i, ({i,r} : Finset V) ∈ dropX L T → Rem L 5 i → hdeg L i ≤ 5
  start : Start (dropX L T) C r

theorem Pattern.prepare (a : Pattern L T C e x r) :
    ∃ w, Exterior (dropX L T) w r C ∧ ∃ X, Palette (dropX L T) w C X := by
  have fail : ¬ Shaded (dropX L T) C := fun c => a.fail (a.pins.col c)
  have wf := a.wf.mono (drop_sub (P := L) (X := T))
  obtain ⟨w,wr,sw⟩ := a.start.move fail a.deg a.ordinary
  have forbid : ∀ i, Shaded (del (dropX L T) i) C → i ∈ C → i = r := by
    intro i si ic
    by_contra ne
    obtain ⟨lo,⟨u,ut,iu⟩,v,vt,iv⟩ := a.contacts i ic ne (a.pins.lift si)
    exact a.pins.excludes a.wf a.fail lo (disjoint_left.mp a.off ic) ut vt iu iv si
  have wc : w ∉ C := by
    intro m
    have eq := forbid _ sw m
    subst w
    have := wf _ wr
    simp at this
  have ext : Exterior (dropX L T) w r C := ⟨wf,fail,
    fun i h => (hdeg_mono drop_sub i).trans (a.cap _ (a.pins.lift h)),forbid,a.rc,wc,wr,
    (hdeg_mono drop_sub w).trans (a.low w wr (a.pins.lift sw)),a.deg,a.start.shades wf⟩
  exact ⟨w,ext,ext.palette sw⟩
end BK9.F.Walk

end

/-! ## Lift -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L E : Finset (Finset V)}
  {C T X Q : Finset V} {e x r w v : V}

def Remote (L : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  Rem L 5 v ∧ v ∉ A ∧ ∀ t ∈ A, ({v,t} : Finset V) ∉ L

def Ordinary (L : Finset (Finset V)) (A : Finset V) : Prop :=
  (∃ Q, Q.card = 5 ∧ OClique L Q ∧ ∀ v ∈ Q, Remote L A v) ∨
  ∃ h z y q t, (∀ v ∈ ({h,z,y,q,t} : Finset V), Remote L A v) ∧
    hdeg L q = 6 ∧ hdeg L t = 6 ∧ q ≠ t ∧ ({q,t} : Finset V) ∉ L ∧
    ({h,z} : Finset V) ∈ L ∧ ({h,y} : Finset V) ∈ L ∧ ({z,y} : Finset V) ∈ L ∧
    ({h,q} : Finset V) ∈ L ∧ ({z,q} : Finset V) ∈ L ∧ ({y,q} : Finset V) ∈ L ∧
    ({h,t} : Finset V) ∈ L ∧ ({z,t} : Finset V) ∈ L ∧ ({y,t} : Finset V) ∈ L

theorem Usable.vert (h : Usable E w r C v) : v ∈ verts E := by
  obtain ⟨⟨_,_,s⟩,_⟩ := h
  exact s.1.1

theorem Pattern.lift (a : Pattern L T C e x r) (b : Exterior (dropX L T) w r C)
    (p : Palette (dropX L T) w C X) (eq : E = dropX (dropX L T) X)
    (out : Output E w r (C ∩ verts E)) : Ordinary L (insert r (T.erase e)) := by
  subst E
  let P := dropX L T
  let J := dropX P X
  let U := Usable J w r (C ∩ verts J)
  have le : J ⊆ L := drop_sub.trans drop_sub
  have back {i j : V} (u : U i) (v : U j) (edge : ({i,j} : Finset V) ∈ L) :
      ({i,j} : Finset V) ∈ J := by
    have pv (k : V) (m : U k) : k ∈ verts P := by
      obtain ⟨g,h,i⟩ := mem_verts.mp m.vert
      exact mem_verts.mpr ⟨g,drop_sub h,i⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨edge,?_⟩,?_⟩
    · rw [disjoint_insert_left,disjoint_singleton_left]
      exact ⟨outside (pv _ u),outside (pv _ v)⟩
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨outside u.vert,outside v.vert⟩
  have degree (v) (m : U v) : hdeg J v < hdeg L v := by
    have n : v ∉ C := fun i => m.2.1 (mem_inter.mpr ⟨i,m.vert⟩)
    exact (p.loss b m.1 n).trans_le (hdeg_mono drop_sub v)
  have rem (v) (m : U v) : Rem L 5 v := a.pins.lift (p.shaded m.1)
  have remote (v) (m : U v) (free : hdeg J v ≤ 4 → ({r,v} : Finset V) ∉ J) :
      Remote L (insert r (T.erase e)) v := by
    have n : v ∉ C := fun i => m.2.1 (mem_inter.mpr ⟨i,m.vert⟩)
    obtain ⟨g,h,i⟩ := mem_verts.mp m.vert
    have vt := outside (show v ∈ verts P from mem_verts.mpr ⟨g,drop_sub h,i⟩)
    refine ⟨rem _ m,fun z => (mem_insert.mp z).elim m.2.2.2 (fun z => vt (mem_erase.mp z).2),?_⟩
    intro t ht edge
    rcases mem_insert.mp ht with rfl|t'
    · have ep : ({v,t} : Finset V) ∈ P := mem_filter.mpr ⟨edge,by
        rw [disjoint_insert_left,disjoint_singleton_left]
        exact ⟨vt,disjoint_left.mp a.off a.rc⟩⟩
      have d := a.low _ ep (rem v m)
      have := degree v m
      apply free (by change hdeg J v < hdeg L v at this; omega)
      rw [pair_comm]
      exact mem_filter.mpr ⟨ep,by
        rw [disjoint_insert_left,disjoint_singleton_left]
        exact ⟨outside m.vert,disjoint_left.mp p.cx a.rc⟩⟩
    exact (mem_erase.mp t').1 ((a.pins.pin _ (mem_erase.mp t').2 _ vt
      (by rwa [pair_comm])).resolve_left n).1
  have clique (Q : Finset V) (n : Q.card = 5) (u : ∀ v ∈ Q, U v)
      (v : V) (hv : v ∈ Q) (edges : ∀ i ∈ Q, i ≠ v → ({v,i} : Finset V) ∈ J) :
      Remote L (insert r (T.erase e)) v := by
    refine remote v (u v hv) ?_
    intro d edge
    have rr : r ∈ Q.erase v := packed (by rw [card_erase_of_mem hv,n]; exact d) (notMem_erase _ _)
      (fun i m => edges _ (mem_erase.mp m).2 (mem_erase.mp m).1) edge
    exact (u r (mem_erase.mp rr).2).2.2.2 rfl
  rcases out with ⟨Q,n,cl,u⟩|⟨h,z,y,q,t,k,qt,u⟩
  · exact .inl ⟨Q,n,fun i hi j hj ij => le (cl i hi j hj ij),
      fun i hi => clique Q n u i hi (fun j hj ji => cl i hi j hj ji.symm)⟩
  obtain ⟨_,_,_,_,qd,_,td,nq,hz,hy,zy,hq,zq,yq,ht,zt,yt⟩ := k
  have qu := u q (by simp)
  have tu := u t (by simp)
  have high (v) (m : U v) (dv : hdeg J v = 5) : hdeg L v = 6 := by
    have := degree _ m
    have := a.cap _ (rem _ m)
    omega
  refine .inr ⟨h,z,y,q,t,?_,high _ qu qd,high _ tu td,nq,fun i => qt (back qu tu i),
    le hz,le hy,le zy,le hq,le zq,le yq,le ht,le zt,le yt⟩
  have ne (i j) (ij : ({i,j} : Finset V) ∈ J) : i ≠ j := by
    rintro rfl
    have := a.wf _ (le ij)
    simp at this
  have five : ({h,z,y,q,t} : Finset V).card = 5 := by
    simp [ne _ _ hz,ne _ _ hy,ne _ _ hq,ne _ _ ht,ne _ _ zy,ne _ _ zq,ne _ _ zt,
      ne _ _ yq,ne _ _ yt,nq]
  intro i hi
  change hdeg J q = 5 at qd
  change hdeg J t = 5 at td
  by_cases tip : i = q ∨ i = t
  · refine remote i (u i hi) fun d => ?_
    rcases tip with rfl|rfl <;> omega
  refine clique _ five u _ hi ?_
  intro j hj ji
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | assumption | (rwa [pair_comm]) | (exfalso; apply tip; simp)
end BK9.F.Walk

end

/-! ## Wide -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {C X A B : Finset V}
  {w r x y : V}

/-- Include isolates when comparing different singleton palettes. -/
structure Wide (P : Finset (Finset V)) (w : V) (C X : Finset V) (x : V) (A B : Finset V) : Prop where
  live : x ∈ verts (dropX P X)
  cover : A ∪ B = (verts P \ X).erase x
  dis : Disjoint A B
  ca : HCol (inside P A) 2
  cb : HCol (inside P B) 2
  pin : (w ∈ insert x A ∧ C ∩ verts P ⊆ insert x B) ∨
    (w ∈ insert x B ∧ C ∩ verts P ⊆ insert x A)

theorem Wide.flip (s : Wide P w C X x A B) : Wide P w C X x B A :=
  ⟨s.live,by rw [union_comm,s.cover],s.dis.symm,s.cb,s.ca,s.pin.symm⟩

theorem verts_sub : verts (dropX P X) ⊆ verts P \ X := by
  intro v mv
  obtain ⟨g,ge,vg⟩ := mem_verts.mp mv
  exact mem_sdiff.mpr ⟨subset_verts (drop_sub ge) vg,outside mv⟩

theorem Wide.left (s : Wide P w C X x A B) : A ⊆ (verts P \ X).erase x :=
  s.cover ▸ subset_union_left

theorem trim {S : Finset V} (h : S ⊆ verts P \ X) :
    inside (dropX P X) (S ∩ verts (dropX P X)) = inside P S := by
  ext g
  rw [mem_inside,mem_inside]
  refine ⟨fun m => ⟨drop_sub m.1,m.2.trans inter_subset_left⟩,?_⟩
  intro i
  have g' : g ∈ dropX P X := mem_filter.mpr ⟨i.1,disjoint_left.mpr
    (fun v hv => (mem_sdiff.mp (h (i.2 hv))).2)⟩
  exact ⟨g',subset_inter i.2 (subset_verts g')⟩

theorem Wide.trim_left (s : Wide P w C X x A B) :
    inside (dropX P X) (A ∩ verts (dropX P X)) = inside P A :=
  trim (s.left.trans (erase_subset ..))

theorem Wide.trim_add (s : Wide P w C X x A B) :
    inside (dropX P X) (insert x (A ∩ verts (dropX P X))) = inside P (insert x A) := by
  rw [← trim (X := X) (insert_subset (verts_sub s.live) (s.left.trans (erase_subset ..))),
    insert_inter_of_mem s.live]

theorem Wide.legal (s : Wide P w C X x A B) (wv : w ∈ verts (dropX P X)) :
    Legal (dropX P X) w (C ∩ verts (dropX P X)) x
      (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)) := by
  let Z := verts (dropX P X)
  have v : Z ⊆ verts P := verts_sub.trans sdiff_subset
  have pin (J K : Finset V) (h : w ∈ insert x J ∧ C ∩ verts P ⊆ insert x K) :
      w ∈ insert x (J ∩ Z) ∧ C ∩ Z ⊆ insert x (K ∩ Z) := by
    rw [← insert_inter_of_mem (show x ∈ Z from s.live),← insert_inter_of_mem (show x ∈ Z from s.live)]
    exact ⟨mem_inter.mpr ⟨h.1,wv⟩,fun i hi =>
      mem_inter.mpr ⟨h.2 ((inter_subset_inter (Subset.refl _) v) hi),(mem_inter.mp hi).2⟩⟩
  refine ⟨⟨s.live,?_,s.dis.mono inter_subset_left inter_subset_left,by rw [s.trim_left]; exact s.ca,
    by rw [s.flip.trim_left]; exact s.cb⟩,s.pin.imp (pin A B) (pin B A)⟩
  rw [← union_inter_distrib_right,s.cover]
  ext v
  simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,verts_sub h.2⟩,h.2⟩⟩

theorem Palette.live (p : Palette P w C X) (d : Exterior P w r C) :
    w ∈ verts (dropX P X) := by
  refine mem_verts.mpr ⟨_,mem_filter.mpr ⟨d.wr,?_⟩,mem_insert_self ..⟩
  rw [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨p.wx,disjoint_left.mp p.cx d.rc⟩

theorem Palette.expand (p : Palette P w C X)
    (s : Legal (dropX P X) w (C ∩ verts (dropX P X)) x A B) :
    ∃ J K, Wide P w C X x J K ∧ J ∩ verts (dropX P X) = A ∧ K ∩ verts (dropX P X) = B := by
  let Z := verts (dropX P X)
  let R := (verts P \ X) \ Z
  have part (J K : Finset V) (l : Split (dropX P X) x J K)
      (m : w ∈ insert x J ∧ C ∩ Z ⊆ insert x K) :
      Wide P w C X x J (K ∪ R) ∧ J ∩ Z = J ∧ (K ∪ R) ∩ Z = K := by
    have xz : x ∈ Z := l.1
    have jz : J ⊆ Z := by change J ⊆ verts _; rw [← l.insert_union]; exact
      (subset_insert ..).trans subset_union_left
    have kz : K ⊆ Z := by change K ⊆ verts _; rw [← l.insert_union]; exact subset_union_right
    have kr : (K ∪ R) ∩ Z = K := by
      ext u
      simp only [mem_inter,mem_union,R,mem_sdiff]
      have := @kz u
      tauto
    refine ⟨⟨l.1,?_,?_,?_,?_,.inl ⟨m.1,?_⟩⟩,inter_eq_left.mpr jz,kr⟩
    · rw [← union_assoc,l.2.1]
      ext i
      change i ∈ Z.erase x ∪ R ↔ _
      simp only [mem_union,R,mem_sdiff,mem_erase]
      have h : i ∈ Z → i ∈ verts P ∧ i ∉ X := fun a => mem_sdiff.mp (verts_sub a)
      grind
    · exact disjoint_union_right.mpr ⟨l.2.2.1,disjoint_left.mpr (fun u a b => (mem_sdiff.mp b).2 (jz a))⟩
    · rw [← drop_full _ jz]; exact l.2.2.2.1
    · have tr := trim (union_subset (kz.trans verts_sub) (sdiff_subset (s := verts P \ X) (t := Z)))
      rw [← tr,kr]; exact l.2.2.2.2
    intro i hi
    obtain ⟨ic,iv⟩ := mem_inter.mp hi
    by_cases iz : i ∈ Z
    · exact insert_subset_insert _ subset_union_left (m.2 (mem_inter.mpr ⟨ic,iz⟩))
    exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨iv,disjoint_left.mp p.cx ic⟩,iz⟩))
  rcases s.2 with m|m
  · obtain ⟨a,b,c⟩ := part A B s.1 m
    exact ⟨_,_,a,b,c⟩
  obtain ⟨a,b,c⟩ := part B A s.1.symm m
  exact ⟨_,_,a.flip,c,b⟩
end BK9.F.Walk

end

/-! ## Scores -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {C X A B : Finset V}
  {w r x : V} {F : Finset V → Prop} {rate : Finset (Finset V) → ℕ}

abbrev score (P : Finset (Finset V)) (rate : Finset (Finset V) → ℕ) (A : Finset V) :=
  rate (inside P A)

abbrev cut (P : Finset (Finset V)) (X C : Finset V) := C ∩ verts (dropX P X)

def MinCost (P : Finset (Finset V)) (w : V) (C : Finset V)
    (F : Finset V → Prop) (n : ℕ) : Prop :=
  ∀ Y, F Y → ∀ y J K, Wide P w C Y y J K → n ≤ scost P J K

def MinRate (P : Finset (Finset V)) (w : V) (C : Finset V)
    (F : Finset V → Prop) (rate : Finset (Finset V) → ℕ) (n m : ℕ) : Prop :=
  ∀ Y, F Y → ∀ y J K, Wide P w C Y y J K → scost P J K = n →
    Directed (dropX P Y) w (cut P Y C) y (J ∩ verts (dropX P Y)) (K ∩ verts (dropX P Y)) →
    hdeg (inside P (insert y J)) y = 2 → m ≤ score P rate (insert y J) + score P rate K

theorem Wide.cost (a : Wide P w C X x A B) :
    scost (dropX P X) (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)) = scost P A B := by
  rw [scost,a.trim_left,a.flip.trim_left,scost]

theorem Wide.primary (a : Wide P w C X x A B) (p : Palette P w C X) (f : F X)
    (min : MinCost P w C F (scost P A B))
    (dir : Directed (dropX P X) w (cut P X C) x (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)))
    (d : hdeg (inside P (insert x A)) x = 2) :
    Primary (dropX P X) w (cut P X C) x (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)) := by
  refine ⟨dir,by rwa [a.trim_add],?_⟩
  intro i J K l
  obtain ⟨M,N,h,rfl,rfl⟩ := p.expand l
  rw [a.cost,h.cost]
  exact min X f i M N h

structure Winner (P : Finset (Finset V)) (w : V) (C : Finset V)
    (F : Finset V → Prop) (rate : Finset (Finset V) → ℕ) (X : Finset V) : Prop where
  chosen : F X
  min : ∀ x A B, Best (dropX P X) w (cut P X C) (score (dropX P X) rate) x A B →
    MinCost P w C F (scost (dropX P X) A B) ∧ MinRate P w C F rate (scost (dropX P X) A B)
      (score (dropX P X) rate (insert x A) + score (dropX P X) rate B)

theorem winner (e : Exterior P w r C) (nonempty : ∃ X, F X)
    (pal : ∀ X, F X → Palette P w C X) (rate : Finset (Finset V) → ℕ) :
    ∃ X, Winner P w C F rate X := by
  classical
  let R n := ∃ X, F X ∧ ∃ x A B, Wide P w C X x A B ∧ scost P A B = n
  have ex : ∃ n, R n := by
    obtain ⟨Y,h⟩ := nonempty
    obtain ⟨i,J,K,l⟩ := (pal Y h).seed
    obtain ⟨M,N,s,_⟩ := (pal Y h).expand l
    exact ⟨_,_,h,i,M,N,s,rfl⟩
  let n := Nat.find ex
  have lo : MinCost P w C F n := fun X f i A B l => Nat.find_min' ex ⟨X,f,i,A,B,l,rfl⟩
  let S m := ∃ X, F X ∧ ∃ x A B, Wide P w C X x A B ∧ scost P A B = n ∧
    Directed (dropX P X) w (cut P X C) x (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)) ∧
    hdeg (inside P (insert x A)) x = 2 ∧ score P rate (insert x A) + score P rate B = m
  have next : ∃ m, S m := by
    obtain ⟨X,f,x,A,B,l,h⟩ := Nat.find_spec ex
    have p := pal X f
    rcases (p.data e).side (l.legal (p.live e)) with ⟨dir,t⟩|⟨dir,t⟩
    · rw [l.trim_add] at t
      exact ⟨_,_,f,x,A,B,l,h,dir,t,rfl⟩
    rw [l.flip.trim_add] at t
    exact ⟨_,_,f,x,B,A,l.flip,by rw [scost_comm,h],dir,t,rfl⟩
  obtain ⟨X,f,x,A,B,l,h,dir,t,q⟩ := Nat.find_spec next
  have p := pal X f
  have prim := l.primary p f (h.symm ▸ lo) dir t
  refine ⟨X,f,?_⟩
  intro y J K b
  obtain ⟨M,N,s,rfl,rfl⟩ := p.expand b.1.1.legal
  have le := b.1.2.2 _ _ _ prim.1.legal
  rw [s.cost,l.cost,h] at le
  have eq := le_antisymm le (lo X f y M N s)
  rw [s.cost,eq]
  refine ⟨lo,?_⟩
  have bound := b.2 _ _ _ prim
  unfold score at bound ⊢
  rw [l.trim_add,l.flip.trim_left] at bound
  intro Y f' z I D s' eq' dir' t'
  exact bound.trans (q.le.trans (Nat.find_min' next ⟨Y,f',z,I,D,s',eq',dir',t',rfl⟩))
end BK9.F.Walk

end

/-! ## Exchange -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {C X A B : Finset V}
  {w r p q t : V} {F : Finset V → Prop} {rate : Finset (Finset V) → ℕ}

def swapX (X : Finset V) (p t : V) := insert p (X.erase t)

theorem Wide.exchange (s : Wide P w C X p A B)
    (px : p ∉ C) (pw : p ≠ w) (qa : q ∈ A)
    (tx : t ∈ X) (tq : ({t,q} : Finset V) ∈ P) :
    Wide P w C (swapX X p t) t A B := by
  have pn := outside s.live
  have q' := mem_erase.mp (s.left qa)
  have c : t ∉ swapX X p t := by
    have : t ≠ p := fun h => pn (h ▸ tx)
    simp [swapX,this]
  have qn : q ∉ swapX X p t :=
    fun h => (mem_insert.mp h).elim q'.1 (fun m => (mem_sdiff.mp q'.2).2 (mem_erase.mp m).2)
  refine ⟨mem_verts.mpr ⟨_,mem_filter.mpr ⟨tq,by simp [disjoint_insert_left,c,qn]⟩,
    mem_insert_self ..⟩,?_,s.dis,s.ca,s.cb,?_⟩
  · rw [s.cover]
    ext v
    simp only [swapX,mem_erase,mem_sdiff,mem_insert]
    grind
  · have m (J K : Finset V) (h : w ∈ insert p J ∧ C ∩ verts P ⊆ insert p K) :
        w ∈ insert t J ∧ C ∩ verts P ⊆ insert t K :=
      ⟨mem_insert_of_mem ((mem_insert.mp h.1).resolve_left pw.symm),fun v a =>
        mem_insert_of_mem ((mem_insert.mp (h.2 a)).resolve_left
          (fun eq => px (eq ▸ (mem_inter.mp a).1)))⟩
    exact s.pin.imp (m A B) (m B A)

theorem Wide.close (s : Wide P w C X t A B) (d : Exterior P w r C)
    (x : F X) (pal : Palette P w C X) {m : ℕ}
    (lo : MinCost P w C F (scost P A B)) (le : MinRate P w C F rate (scost P A B) m)
    (lt : score P rate (insert t B) + score P rate A < m) :
    Tight P t A := by
  have data := pal.data d
  rcases data.side (s.legal (pal.live d)) with ⟨dir,h⟩|⟨dir,h⟩
  · rw [s.trim_add] at h
    have pr := s.primary pal x lo dir h
    have g := (tight_of_min (Legal (dropX P X) w (cut P X C)) data.wf pr.1.1 (pr.1.fail data.blocked)
      (fun _ u a => (pr.1.shift u a).legal) pr.2.2 pr.2.1).1
    obtain ⟨wf,fail,small,hole⟩ := g
    unfold smark at hole
    rw [s.trim_add] at wf fail small hole
    exact ⟨wf,fail,small,hole⟩
  rw [s.flip.trim_add] at h
  exact (not_le_of_gt lt (le X x _ _ _ s.flip (scost_comm ..) dir h)).elim

/-- A matched pair p,q comes from a triangle p,q,t with t in X. Adding
p or t increases the count in a set missing both exactly when q is there. -/
def Charge (P : Finset (Finset V)) (rate : Finset (Finset V) → ℕ) (p q t : V) : Prop :=
  ∀ S, p ∉ S → t ∉ S →
    score P rate (insert p S) = score P rate S + (if q ∈ S then 1 else 0) ∧
    score P rate (insert t S) = score P rate S + (if q ∈ S then 1 else 0)

theorem Wide.traded (s : Wide P w C X p A B) (d : Exterior P w r C)
    (chosen : Winner P w C F rate X) (pal : ∀ Y, F Y → Palette P w C Y)
    (best : Best (dropX P X) w (cut P X C) (score (dropX P X) rate) p
      (A ∩ verts (dropX P X)) (B ∩ verts (dropX P X)))
    (pc : p ∉ C) (pw : p ≠ w) (qa : q ∈ A)
    (tx : t ∈ X) (tq : ({t,q} : Finset V) ∈ P)
    (bill : Charge P rate p q t) (go : hdeg (dropX P X) p = 5 → F (swapX X p t)) :
    Tight P t A := by
  obtain ⟨lo,le⟩ := chosen.min _ _ _ best
  unfold score at le
  rw [s.cost] at lo le
  rw [s.trim_add,s.flip.trim_left] at le
  have pt (J K) (a : Wide P w C X p J K) : p ∉ J ∧ t ∉ J :=
    ⟨fun h => (mem_erase.mp (a.left h)).1 rfl,
      fun h => (mem_sdiff.mp (mem_erase.mp (a.left h)).2).2 tx⟩
  have ca := bill A (pt _ _ s).1 (pt _ _ s).2
  have cb := bill B (pt _ _ s.flip).1 (pt _ _ s.flip).2
  have qb := disjoint_left.mp s.dis qa
  simp only [qa,qb,ite_true,ite_false] at ca cb
  have next : F (swapX X p t) := by
    apply go
    have data := (pal X chosen.chosen).data d
    have legal := best.1.1.legal
    have hi := data.cap p ⟨_,_,legal⟩
    have dir := legal.flip.both (fun h => pc (mem_inter.mp h).1) pw
    have low := le_hdeg_of_rem (data.wf.mono (inside_subset ..)) (dir.fail data.blocked)
      dir.1.rem_side
    have sum := legal.1.side_add_le data.wf
    have two := best.1.2.1
    by_contra ne
    have eq : hdeg (inside P (insert p B)) p = 2 := by
      rw [← s.flip.trim_add]
      omega
    have bound := le _ chosen.chosen _ _ _ s.flip (scost_comm ..) dir eq
    change score P rate (insert p A) + score P rate B ≤ score P rate (insert p B) + score P rate A at bound
    omega
  have tr := s.exchange pc pw qa tx tq
  apply tr.close d next (pal _ next) lo (rate := rate) le
  change score P rate (insert t B) + score P rate A < score P rate (insert p A) + score P rate B
  omega
end BK9.F.Walk

end
