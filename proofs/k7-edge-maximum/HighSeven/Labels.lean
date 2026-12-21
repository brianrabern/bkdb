import HighSeven.Transfer

/-! ## Branch.Closing -/

section
/-! Two returning triangles produce a five-clique on removable vertices or a fork. Adapted from lean-a021/Hyper/Returning. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

variable {x : V} {A B : Finset V}
/-- **Lemma N.**  A low vertex `w` of the mark of `A`, adjacent to a neighbour `y ∈ B` of the
hole, is adjacent to every other neighbour `y' ∈ B` of the hole. -/
theorem ret_cross (hC : Four E) (hl : LowSplit E x A B) {w y y' : V} (hw : w ∈ smark E x A)
    (hwl : Low E w) (hwx : w ≠ x) (hy : y ∈ B) (hyw : ({y, w} : Finset V) ∈ E)
    (hxy : ({x, y} : Finset V) ∈ E) (hy' : y' ∈ B)
    (hxy' : ({x, y'} : Finset V) ∈ E) : ({w, y'} : Finset V) ∈ E := by
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hwA : w ∈ A := (mem_insert.mp (smark_subset hw)).resolve_left hwx
  have hwB : w ∉ B := fun h => disjoint_left.mp hdis hwA h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hy
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hy)
  have hyw' : y ≠ w := fun h : y = w => hwB (h ▸ hy)
  have hlB : LowSplit E x B A := hl.symm
  have hlw : LowSplit E w ((insert x A).erase w) B :=
    hC.of_smark hl.1 (hC.tight hl) hw hwl.2
  have hlw' : LowSplit E w B ((insert x A).erase w) := hlw.symm
  have hyTw : y ∈ smark E w B := by
    rcases hC.nbr hlw (by rwa [pair_comm]) hyw' with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  have hyT : y ∈ smark E x B := by
    rcases hC.nbr hl hxy hyx with h | h
    · exact absurd h.1 hyA
    · exact h.2
  exact (meet hC hC hlB.1 hlw'.1 (hC.tight hlB) (hC.tight hlw') rfl
    hyT hyTw hyx hyw' hy' hxy').2

theorem k5minus_of_retInput (hC : Four E) (h : RetInput E) :
    (∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 4 u) ∨ ∃ l₁ l₂ l₃ p q, K5Minus E l₁ l₂ l₃ p q := by
  obtain ⟨x, A, B, z, z', y, hl, hz, hzl, hzx, hxz, hz', hz'x, hz'z, hxz', hyl, hyB, hyz, hyz'⟩ := h
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hzA : z ∈ A := (mem_insert.mp (smark_subset hz)).resolve_left hzx
  have hz'A : z' ∈ A := (mem_insert.mp (smark_subset hz')).resolve_left hz'x
  have hzB : z ∉ B := fun h => disjoint_left.mp hdis hzA h
  have hz'B : z' ∉ B := fun h => disjoint_left.mp hdis hz'A h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hyB
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hyB)
  have hyz_ne : y ≠ z := fun h : y = z => hzB (h ▸ hyB)
  have hyz'_ne : y ≠ z' := fun h : y = z' => hz'B (h ▸ hyB)
  have hlB : LowSplit E x B A := hl.symm
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hlB.1
  -- Step 1: move the hole to `z`
  have hl1 : LowSplit E z ((insert x A).erase z) B :=
    hC.of_smark hl.1 (hC.tight hl) hz hzl.2
  have hl1' : LowSplit E z B ((insert x A).erase z) := hl1.symm
  have hy1 : y ∈ smark E z B := by
    rcases hC.nbr hl1 (by rwa [pair_comm]) hyz_ne with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  -- Step 2: move the hole to `y`
  have hl2 : LowSplit E y ((insert z B).erase y) ((insert x A).erase z) :=
    hC.of_smark hl1'.1 (hC.tight hl1') hy1 hyl.2
  have hl2' : LowSplit E y ((insert x A).erase z) ((insert z B).erase y) := hl2.symm
  have hz'2 : z' ∈ smark E y ((insert x A).erase z) := by
    rcases hC.nbr hl2 hyz' hyz'_ne.symm with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hz'z h'
      · exact hz'B h'
    · exact h.2
  have hxA1 : x ∈ (insert x A).erase z := mem_erase.mpr ⟨hzx.symm, mem_insert_self _ _⟩
  have hz'A1 : z' ∈ (insert x A).erase z := mem_erase.mpr ⟨hz'z, mem_insert_of_mem hz'A⟩
  have hz'x_edge : ({z', x} : Finset V) ∈ E := by
    rwa [pair_comm]
  have hzz' : ({z, z'} : Finset V) ∈ E := by
    obtain ⟨b, hbx, -, hbS, hb, -⟩ := partner hC hl.1 (hC.tight hl) hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl2'.1 (hC.tight hl2') hz'2 (a := y)
      (by rwa [pair_comm]) (mem_insert_self _ _)
    have hr : x = r := (hall x hz'x_edge (mem_insert_of_mem hxA1)).resolve_left hyx.symm
    by_cases hbz : b = z
    · rw [pair_comm, ← hbz]
      exact hb
    · exfalso
      have hbA : b ∈ A := (mem_insert.mp (smark_subset hbS)).resolve_left hbx
      have hbA1 : b ∈ (insert x A).erase z := mem_erase.mpr ⟨hbz, smark_subset hbS⟩
      rcases hall b hb (mem_insert_of_mem hbA1) with h | h
      · exact hyA (h ▸ hbA)
      · exact hbx (h.trans hr.symm)
  have hx2 : x ∈ smark E y ((insert x A).erase z) :=
    smark_closed hC hl2'.1 (hC.tight hl2') hz'x_edge
      (pair_sub (mem_insert_of_mem hz'A1) (mem_insert_of_mem hxA1)) (by simp) hz'2 (by simp)
  have hxy : ({x, y} : Finset V) ∈ E := by
    obtain ⟨b, hbz', -, hbT, hb, -⟩ := partner hC hl2'.1 (hC.tight hl2') hx2 (a := z') hxz'
      (mem_insert_of_mem hz'A1)
    rcases mem_insert.mp (smark_subset hbT) with h | h
    · rw [← h]
      exact hb
    · exfalso
      obtain ⟨hbz, hbxA⟩ := mem_erase.mp h
      obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl.1 (hC.tight hl) hxS (a := z) hxz
        (mem_insert_of_mem hzA)
      have hr : z' = r := (hall z' hxz' (mem_insert_of_mem hz'A)).resolve_left hz'z
      rcases hall b hb hbxA with h' | h'
      · exact hbz h'
      · exact hbz' (h'.trans hr.symm)
  -- Step 3: the other neighbour `y'` of `x` on the side `B`
  obtain ⟨y', hy'y, hy'x, hy'T, hxy', -⟩ := partner hC hlB.1 (hC.tight hlB) hxT (a := y) hxy
    (mem_insert_of_mem hyB)
  have hy'B : y' ∈ B := (mem_insert.mp (smark_subset hy'T)).resolve_left hy'x
  have hy'A : y' ∉ A := fun h => disjoint_left.mp hdis h hy'B
  have hy'z : y' ≠ z := fun h : y' = z => hzB (h ▸ hy'B)
  have hy'z' : y' ≠ z' := fun h : y' = z' => hz'B (h ▸ hy'B)
  have hy'x_edge : ({y', x} : Finset V) ∈ E := by
    rw [pair_comm]
    exact hxy'
  have hzy' : ({z, y'} : Finset V) ∈ E :=
    ret_cross hC hl hz hzl hzx hyB hyz hxy hy'B hxy'
  -- Step 4: move the hole back to `x`
  have hl3 : LowSplit E x ((insert y ((insert x A).erase z)).erase x) ((insert z B).erase y) :=
    hC.of_smark hl2'.1 (hC.tight hl2') hx2 hl.2
  have hl3' : LowSplit E x ((insert z B).erase y) ((insert y ((insert x A).erase z)).erase x) :=
    hl3.symm
  have hy'3 : y' ∈ smark E x ((insert z B).erase y) := by
    rcases hC.nbr hl3 hxy' hy'x with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hy'y h'
      · rcases mem_insert.mp (mem_erase.mp h').2 with h'' | h''
        · exact hy'x h''
        · exact hy'A h''
    · exact h.2
  have hyy' : ({y, y'} : Finset V) ∈ E := by
    obtain ⟨w, hwx, -, hwT, hw, -⟩ := partner hC hlB.1 (hC.tight hlB) hy'T (a := x) hy'x_edge
      (mem_insert_self _ _)
    have hwB : w ∈ B := (mem_insert.mp (smark_subset hwT)).resolve_left hwx
    by_cases hwy : w = y
    · rw [pair_comm, ← hwy]
      exact hw
    · exfalso
      obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl3'.1 (hC.tight hl3') hy'3 (a := x) hy'x_edge
        (mem_insert_self _ _)
      have hzB2 : z ∈ (insert z B).erase y := mem_erase.mpr ⟨hyz_ne.symm, mem_insert_self _ _⟩
      have hr : z = r :=
        (hall z (by rwa [pair_comm]) (mem_insert_of_mem hzB2)).resolve_left hzx
      have hwB2 : w ∈ (insert z B).erase y := mem_erase.mpr ⟨hwy, mem_insert_of_mem hwB⟩
      rcases hall w hw (mem_insert_of_mem hwB2) with h | h
      · exact hwx h
      · have hwz : w = z := h.trans hr.symm
        exact hzB (hwz ▸ hwB)
  -- Step 5
  have hz'rem : Rem E 4 z' := rem_of_mem_smark hC hl.1 (hC.tight hl) hz'
  have hy'rem : Rem E 4 y' := rem_of_mem_smark hC hlB.1 (hC.tight hlB) hy'T
  have hclique : ({z', y'} : Finset V) ∈ E → ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 4 u := by
    intro hz'y'
    refine ⟨{x, z, z', y, y'}, ?_, ?_, ?_⟩
    · exact card_five hzx.symm hz'x.symm hyx.symm hy'x.symm hz'z.symm hyz_ne.symm hy'z.symm
        hyz'_ne.symm hy'z'.symm hy'y.symm
    · exact oclique_five hxz hxz' hxy hxy' hzz' (by rwa [pair_comm]) hzy'
        (by rwa [pair_comm]) hz'y' hyy'
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      · exact hl.low.1
      · exact hzl.1
      · exact hz'rem
      · exact hyl.1
      exact hy'rem
  rcases hdeg_of_mem_smark hC hl.1 (hC.tight hl) hz' with hz4 | hz5
  · exact Or.inl (hclique (ret_cross hC hl hz' ⟨hz'rem, hz4⟩ hz'x hyB hyz' hxy hy'B hxy'))
  rcases hdeg_of_mem_smark hC hlB.1 (hC.tight hlB) hy'T with hy4 | hy5
  · refine Or.inl (hclique ?_)
    have hl4 : LowSplit E y' ((insert x B).erase y') A :=
      hC.of_smark hlB.1 (hC.tight hlB) hy'T hy4
    have hl4' : LowSplit E y' A ((insert x B).erase y') := hl4.symm
    have hz4' : z ∈ smark E y' A := by
      rcases hC.nbr hl4 (by rwa [pair_comm]) hy'z.symm with h | h
      · exfalso
        rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
        · exact hzx h'
        · exact hzB h'
      · exact h.2
    have hz'4 : z' ∈ smark E y' A :=
      smark_closed hC hl4'.1 (hC.tight hl4') hzz'
        (pair_sub (mem_insert_of_mem hzA) (mem_insert_of_mem hz'A)) (by simp) hz4' (by simp)
    obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := neighbors hC hl4'.1 (hC.tight hl4') hz'4
    by_cases hay : a = y'
    · rw [← hay]
      exact hea
    by_cases hby : b = y'
    · rw [← hby]
      exact heb
    exfalso
    have haA : a ∈ A := (mem_insert.mp (smark_subset ha)).resolve_left hay
    have hbA : b ∈ A := (mem_insert.mp (smark_subset hb)).resolve_left hby
    obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl.1 (hC.tight hl) hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    have h1 := (hall a hea (mem_insert_of_mem haA)).resolve_left (fun h : a = x => hxA (h ▸ haA))
    have h2 := (hall b heb (mem_insert_of_mem hbA)).resolve_left (fun h : b = x => hxA (h ▸ hbA))
    exact hab (h1.trans h2.symm)
  · exact Or.inr ⟨x, z, y, z', y', hl.low, hzl, hyl, hz'rem, hz5, hy'rem, hy5, hy'z'.symm,
      hxz, hxy, by rwa [pair_comm], hxz', hzz', hyz', hxy', hzy', hyy'⟩

end BK9.Branch

end

/-! ## Mark -/

section
/- Local versions of Hyper.Split and Hyper.Low. Only the specified palette
needs to be tight. Global four-colour failure is never assumed. -/
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {x y : V} {A B : Finset V}

structure Tight (E : Finset (Finset V)) (x : V) (A : Finset V) : Prop where
  wf : WF (inside E (insert x A))
  fail : ¬ HCol (inside E (insert x A)) 2
  small : ∀ u, Rem (inside E (insert x A)) 2 u → hdeg (inside E (insert x A)) u ≤ 2
  hole : x ∈ smark E x A

theorem Tight.closed (t : Tight E x A) {e : Finset V} (he : e ∈ E) (ha : e ⊆ insert x A)
    {u : V} (hu : u ∈ e) (hm : u ∈ smark E x A) : e ⊆ smark E x A :=
  markOf_closed t.wf t.fail t.small (mem_inside.mpr ⟨he,ha⟩) hu hm

theorem Tight.shift (t : Tight E x A) (hy : y ∈ smark E x A) :
    Tight E y ((insert x A).erase y) := by
  constructor <;> unfold smark at * <;> rw [insert_erase (smark_subset hy)]
  · exact t.wf
  · exact t.fail
  · exact t.small
  · exact hy

theorem Tight.parity (t : Tight E x A) (P : V → Prop)
    (sep : ∀ u ∈ smark E x A, ∀ v ∈ smark E x A, u ≠ v → ({u,v} : Finset V) ∈ E → P u ∨ P v) :
    ∃ u ∈ smark E x A, ∃ v ∈ smark E x A, P u ∧ P v ∧ u ≠ v ∧ ({u,v} : Finset V) ∈ E := by
  classical
  by_contra! no
  obtain ⟨c,hc,good⟩ := (mem_markOf t.wf t.fail).mp t.hole
  refine t.fail ⟨fun v => if v ∈ smark E x A then (if P v then 1 else 0) else c v,?_,?_⟩
  · intro v
    dsimp only
    split_ifs <;> first | decide | exact hc v
  · intro e he
    by_cases touch : ∃ w ∈ e, w ∈ smark E x A
    · obtain ⟨w,we,wm⟩ := touch
      have sub := markOf_closed t.wf t.fail t.small he we wm
      obtain ⟨v,vw,rfl⟩ := eq_pair_of_card_two (markOf_ordinary t.wf t.fail t.small he we wm) we
      have vm : v ∈ smark E x A := sub (by simp)
      refine ⟨w,by simp,v,by simp,?_⟩
      simp only [wm,vm,ite_true]
      have edge := (mem_inside.mp he).1
      have either := sep w wm v vm vw.symm edge
      by_cases pw : P w
      · have pv : ¬ P v := fun h => no w wm v vm pw h vw.symm edge
        simp [pw,pv]
      · simp [pw,either.resolve_left pw]
    push Not at touch
    obtain ⟨a,ha,b,hb,ne⟩ := good e (mem_del.mpr ⟨he, fun h => touch x h t.hole⟩)
    exact ⟨a,ha,b,hb,by simpa only [touch a ha,touch b hb,ite_false]⟩

/-- Any family closed under moves on this one enlarged side suffices. -/
theorem tight_of_min (family : V → Finset V → Finset V → Prop) (wf : WF E)
    (s : Split E x A B) (fail : ¬ HCol (inside E (insert x A)) 2)
    (legal : ∀ u ∈ insert x A, Split E u ((insert x A).erase u) B →
       family u ((insert x A).erase u) B)
    (best : ∀ v C D, family v C D → scost E A B ≤ scost E C D)
    (two : hdeg (inside E (insert x A)) x = 2) :
    Tight E x A ∧ ∀ u ∈ smark E x A, family u ((insert x A).erase u) B ∧
      scost E ((insert x A).erase u) B = scost E A B := by
  have hw := wf.mono (inside_subset E (insert x A))
  have move : ∀ u, Rem (inside E (insert x A)) 2 u →
      family u ((insert x A).erase u) B ∧ scost E ((insert x A).erase u) B = scost E A B ∧
        hdeg (inside E (insert x A)) u = 2 := by
    intro u rem
    have lo := le_hdeg_of_rem hw fail rem
    have um := (mem_markOf hw fail).mpr rem
    have h : u ∈ insert x A := smark_subset um
    have ub : u ∉ B := by
      rcases mem_insert.mp h with rfl|a
      · exact s.notMem_right
      exact disjoint_left.mp s.2.2.1 a
    have ok := legal u h (by
      refine ⟨?_,?_,?_,?_,s.2.2.2.2⟩
      · rw [← s.insert_union]; exact mem_union_left _ h
      · rw [← s.insert_union,erase_union_distrib,erase_eq_of_notMem ub]
      · exact (disjoint_insert_left.mpr ⟨s.notMem_right,s.2.2.1⟩).mono_left (erase_subset ..)
      · rw [← del_inside]; exact rem)
    have b := best _ _ _ ok
    have c := scost_move s u
    exact ⟨ok,by omega,by omega⟩
  refine ⟨⟨hw,fail,fun u hu => (move u hu).2.2.le,(mem_markOf hw fail).mpr s.rem_side⟩,?_⟩
  intro u hu
  obtain ⟨f,c,-⟩ := move u ((mem_markOf hw fail).mp hu)
  exact ⟨f,c⟩
end BK9.F.Walk

end

/-! ## Hit -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {x p : V} {R B : Finset V}

noncomputable def path (E : Finset (Finset V)) (p : V) (R : Finset V) : Finset V :=
  (smark E p R).erase p

def Closed (E : Finset (Finset V)) (K B : Finset V) : Prop :=
  K ⊆ B ∧ ∀ e ∈ E, e ⊆ B → (∃ u ∈ e, u ∈ K) → e ⊆ K

def Sees (E : Finset (Finset V)) (p : V) (R : Finset V) (x : V) : Prop :=
  ∀ z ∈ R, ({p,z} : Finset V) ∈ E → ({x,z} : Finset V) ∈ E

def Returns (E : Finset (Finset V)) (p : V) (R : Finset V) (x : V) : Prop :=
  Sees E p R x ∧ ∃ B, Tight E x B ∧ path E p R ⊆ B ∧ x ∉ B

theorem Tight.path_closed (t : Tight E p R) (pr : p ∉ R) : Closed E (path E p R) R := by
  refine ⟨fun u hu => mem_of_smark_ne (mem_erase.mp hu).2 (mem_erase.mp hu).1,?_⟩
  rintro e he er ⟨u,hu,uk⟩ v hv
  exact mem_erase.mpr ⟨fun h => pr (h ▸ er hv),
    t.closed he (er.trans (subset_insert ..)) hu (mem_erase.mp uk).2 hv⟩

/-- Adapts Branch.Return.hit_case to two local marks, without Four or OptSplit. -/
theorem hit (old : Tight E p R) (now : Tight E x B) (pr : p ∉ R)
    (closed : Closed E (path E p R) B)
    {w : V} (hwT : w ∈ smark E x B) (hwK : w ∈ path E p R) : Sees E p R x := by
  obtain ⟨hKB,hclB⟩ := closed
  have hwfr := old.wf
  have hFr := old.fail
  have hoptr := old.small
  have hKS : path E p R ⊆ smark E p R := erase_subset _ _
  have hrxK : p ∉ path E p R := notMem_erase _ _
  have hrxS := old.hole
  -- both neighbours of the record's hole lie in `I = T ∩ K r`
  have hI : ∀ a, ({p, a} : Finset V) ∈ inside E (insert p R) → a ≠ p →
      a ∈ smark E x B ∩ path E p R := by
    intro a ha hah
    refine mark_both_nbrs hwfr hFr hoptr hrxS (I := smark E x B ∩ path E p R)
      (fun u hu => hKS (mem_inter.mp hu).2) (fun h => hrxK (mem_inter.mp h).2)
      ⟨w, mem_inter.mpr ⟨hwT, hwK⟩⟩ ?_ ha hah
    rintro e he hrxe ⟨u, hue, hu⟩
    obtain ⟨heE, heA⟩ := mem_inside.mp he
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    have h1 : e ⊆ smark E p R := old.closed heE heA hue (hKS huK)
    have h2 : e ⊆ path E p R := fun y hy =>
      mem_erase.mpr ⟨fun h : y = p => hrxe (h ▸ hy), h1 hy⟩
    have h3 : e ⊆ insert x B := fun y hy => mem_insert_of_mem (hKB (h2 hy))
    have h4 : e ⊆ smark E x B := now.closed heE h3 hue huT
    exact fun y hy => mem_inter.mpr ⟨h4 hy, h2 hy⟩
  -- a vertex of `I` adjacent to the record's hole is adjacent to the current hole
  have hclaim : ∀ u, u ∈ smark E x B ∩ path E p R → ({p, u} : Finset V) ∈ E →
      ({x, u} : Finset V) ∈ E := by
    intro u hu hrxu
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    by_contra hno
    obtain ⟨a, b, hab, hau, hbu, -, -, hae, hbe, -⟩ :=
      markOf_pair now.wf now.fail now.small huT
    have huB : u ∈ B := hKB huK
    have aux : ∀ c, ({u, c} : Finset V) ∈ inside E (insert x B) →
        c ∈ path E p R ∧ ({u, c} : Finset V) ∈ inside E (insert p R) := by
      intro c hce
      obtain ⟨hceE, hcesub⟩ := mem_inside.mp hce
      have hcx : c ≠ x := by
        intro hcx
        refine hno ?_
        rw [pair_comm, ← hcx]
        exact hceE
      have hcB : c ∈ B := (mem_insert.mp (hcesub (by simp))).resolve_left hcx
      have hK := hclB _ hceE (pair_subset_of_mem huB hcB) ⟨u, by simp, huK⟩
      exact ⟨hK (by simp), mem_inside.mpr ⟨hceE, fun y hy => smark_subset (hKS (hK hy))⟩⟩
    obtain ⟨haK, haF⟩ := aux a hae
    obtain ⟨hbK, hbF⟩ := aux b hbe
    have hrF : ({p, u} : Finset V) ∈ inside E (insert p R) :=
      mem_inside.mpr ⟨hrxu, pair_subset_of_mem (mem_insert_self _ _) (smark_subset (hKS huK))⟩
    have hnot : ∀ c, c ∈ path E p R → ({u, c} : Finset V) ≠ {p, u} := by
      intro c hc h
      have hmem : p ∈ ({u, c} : Finset V) := h ▸ (by simp)
      rcases mem_insert.mp hmem with h' | h'
      · exact hrxK (h' ▸ huK)
      · exact hrxK (mem_singleton.mp h' ▸ hc)
    rcases three_edges (markOf_hdeg old.wf old.fail old.small (hKS huK)).le haF hbF hrF
      (by simp) (by simp) (by simp) with h | h | h
    · exact hab (pair_right_eq h hau)
    · exact hnot a haK h
    · exact hnot b hbK h
  intro z zr edge
  exact hclaim z (hI z (mem_inside.mpr ⟨edge,pair_subset_of_mem (mem_insert_self ..)
    (mem_insert_of_mem zr)⟩) (fun eq => pr (eq ▸ zr))) edge
end BK9.F.Walk

end

/-! ## Walk -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {D : Prop} {x y p : V} {A B C R T Y : Finset V}

/-- Every contact from an eligible future hole in Y would yield D.
The two guarded records will satisfy this vacuously. -/
def Safe (E : Finset (Finset V)) (U : V → Prop) (D : Prop)
    (p : V) (R Y : Finset V) : Prop :=
  ∀ y ∈ Y, U y → Returns E p R y → D

def Cover (E : Finset (Finset V)) (U : V → Prop) (D : Prop) (A T Y : Finset V) : Prop :=
  ∀ u ∈ T, u ∈ A → ∃ p R, Tight E p R ∧ p ∉ R ∧ u ∈ path E p R ∧
    path E p R ⊆ T ∧ Closed E (path E p R) A ∧ Safe E U D p R Y

theorem keep (t : Tight E x A) (hx : x ∉ A)
    (fresh : ∀ u ∈ smark E x A, u ≠ x → u ∉ T)
    (ym : y ∈ smark E x A) (cl : Closed E C A) (ct : C ⊆ T) :
    Closed E C ((insert x A).erase y) := by
  have avoid : ∀ u ∈ C, u ∉ smark E x A := fun u hu um =>
    fresh u um (fun e => hx (e ▸ cl.1 hu)) (ct hu)
  refine ⟨fun u hu => mem_erase.mpr
    ⟨fun e => avoid u hu (e.symm ▸ ym),mem_insert_of_mem (cl.1 hu)⟩,?_⟩
  rintro e he ha ⟨v,ve,vc⟩
  have sub := ha.trans (erase_subset ..)
  by_cases xe : x ∈ e
  · exact (avoid v vc (t.closed he sub xe t.hole ve)).elim
  exact cl.2 e he (fun u hu => (mem_insert.mp (sub hu)).resolve_left
    (fun h => xe (h ▸ hu))) ⟨v,ve,vc⟩

structure History (E : Finset (Finset V)) (U : V → Prop) (D : Prop) (x : V) (A B T : Finset V) :
    Prop where
  cur : x ∈ T
  next : Cover E U D A T (insert x (B \ T))
  other : Cover E U D B T (A \ T)

theorem History.advance (h : History E U D x A B T) (s : Split E x A B)
    (t : Tight E x A) (fresh : ∀ u ∈ smark E x A, u ≠ x → u ∉ T)
    (ym : y ∈ smark E x A) (yx : y ≠ x)
    (ok : Safe E U D y ((insert x A).erase y) (B \ T)) :
    History E U D y B ((insert x A).erase y) (T ∪ smark E x A) := by
  have ya := mem_of_smark_ne ym yx
  refine ⟨mem_union_right _ ym,?_,?_⟩
  · intro u ut ub
    have ot : u ∈ T := (mem_union.mp ut).resolve_right fun um => by
      rcases mem_insert.mp (smark_subset um) with rfl|ua
      · exact s.notMem_right ub
      exact disjoint_left.mp s.2.2.1 ua ub
    obtain ⟨p,R,tr,pr,uk,kt,cl,safe⟩ := h.other u ot ub
    refine ⟨p,R,tr,pr,uk,kt.trans subset_union_left,cl,?_⟩
    intro v hv
    apply safe v
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_sdiff.mpr ⟨ya,fresh _ ym yx⟩
    obtain ⟨va,vt⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_insert.mp (mem_erase.mp va).2).resolve_left
      (fun e => vt (mem_union_right _ (e.symm ▸ t.hole))),fun m => vt (mem_union_left _ m)⟩
  · intro u ut ua
    have sub : B \ (T ∪ smark E x A) ⊆ B \ T :=
      sdiff_subset_sdiff (Subset.refl _) subset_union_left
    by_cases um : u ∈ smark E x A
    · have ty := t.shift ym
      have yn := notMem_erase y (insert x A)
      refine ⟨y,_,ty,yn,?_,?_,ty.path_closed yn,fun v hv => ok v (sub hv)⟩
      · rw [path,smark_move_eq (smark_subset ym)]
        exact mem_erase.mpr ⟨(mem_erase.mp ua).1,um⟩
      · rw [path,smark_move_eq (smark_subset ym)]
        exact (erase_subset ..).trans subset_union_right
    have old := (mem_union.mp ut).resolve_right um
    have oa := (mem_insert.mp (mem_erase.mp ua).2).resolve_left (fun e => um (e.symm ▸ t.hole))
    obtain ⟨p,R,tr,pr,uk,kt,cl,safe⟩ := h.next u old oa
    exact ⟨p,R,tr,pr,uk,kt.trans subset_union_left,keep t s.notMem_left fresh ym cl kt,
      fun v hv => safe v (mem_insert_of_mem (sub hv))⟩

variable {L : V → Finset V → Finset V → Prop}

/-- L can be restricted to states containing specified pins. No condition on
the other side's mark or on the number of degree-three vertices occurs. -/
theorem walk (basic : ∀ x A B, L x A B → Split E x A B ∧ Tight E x A ∧ U x)
    (Z : Finset V)
    (step : ∀ x A B, L x A B → (∀ z ∈ Z, z ∉ smark E x A) →
      ∃ y ∈ smark E x A, y ≠ x ∧ L y B ((insert x A).erase y) ∧
        Safe E U D y ((insert x A).erase y) B)
    (avoid : ∀ x A B, L x A B → x ∉ Z)
    {x : V} {A B T : Finset V} (l : L x A B) (h : History E U D x A B T) (zt : Z ⊆ T) : D := by
  by_cases hit' : ∃ w ∈ smark E x A, w ≠ x ∧ w ∈ T
  · obtain ⟨w,wm,wx,wt⟩ := hit'
    obtain ⟨p,R,tr,pr,wk,_,cl,safe⟩ := h.next w wt (mem_of_smark_ne wm wx)
    obtain ⟨s,t,ux⟩ := basic x A B l
    exact safe x (mem_insert_self ..) ux ⟨hit tr t pr cl wm wk,_,t,cl.1,s.notMem_left⟩
  push Not at hit'
  obtain ⟨s,t,_⟩ := basic x A B l
  have fresh : ∀ z ∈ Z, z ∉ smark E x A :=
    fun z hz m => hit' z m (fun e => avoid x A B l (e ▸ hz)) (zt hz)
  obtain ⟨y,ym,yx,next,safe⟩ := step x A B l fresh
  have yt : y ∉ T := hit' y ym yx
  have h' := h.advance s t hit' ym yx (fun v hv => safe v (mem_sdiff.mp hv).1)
  exact walk basic Z step avoid next h' (zt.trans subset_union_left)
termination_by ((verts E) \ T).card
decreasing_by
  apply card_lt_card
  refine (ssubset_iff_of_subset (sdiff_subset_sdiff (Subset.refl _) subset_union_left)).mpr
    ⟨y,mem_sdiff.mpr ⟨(basic _ _ _ next).1.1,yt⟩,?_⟩
  exact fun a => (mem_sdiff.mp a).2 (mem_union_right _ ym)
end BK9.F.Walk

end

/-! ## Protected -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {L : V → Finset V → Finset V → Prop}
  {x h y p w r k : V} {A B C T : Finset V}

/-- The three available vertices p,z,y and both tight sides of the
recorded split, with the returning vertex on the opposite side. -/
def Back (E : Finset (Finset V)) (U : V → Prop) (L : V → Finset V → Finset V → Prop) : Prop :=
  ∃ p A B z y, L p B A ∧ Tight E p A ∧ z ∈ A ∧ U z ∧ ({p,z} : Finset V) ∈ E ∧
    y ∈ B ∧ U y ∧ Returns E p A y

/-- Local hypotheses at accessible states, with w potentially exceptional. -/
structure Family (E : Finset (Finset V)) (U : V → Prop)
    (L : V → Finset V → Finset V → Prop) (w : V) : Prop where
  basic : ∀ x A B, L x A B → Split E x A B ∧ Tight E x A ∧ U x
  unavail : ¬ U w
  sep : ∀ x A B, L x A B → w ∉ smark E x A → ∀ u ∈ smark E x A, ∀ v ∈ smark E x A,
    u ≠ v → ({u,v} : Finset V) ∈ E → U u ∨ U v
  switch : ∀ x A B, L x A B → ∀ u ∈ smark E x A, U u → L u B ((insert x A).erase u)

theorem Family.continueFrom (f : Family E U L w) (l : L x A B) (h : History E U (Back E U L) x A B T)
    (guard : w ∈ T ∨ ∀ i J K, L i J K → w ∉ smark E i J) : Back E U L := by
  let Z := T ∩ {w}
  refine walk f.basic Z ?_ ?_ l h inter_subset_left
  · intro i J K state out
    have t := (f.basic _ _ _ state).2.1
    have gone : w ∉ smark E i J := guard.elim
      (fun wt => out w (mem_inter.mpr ⟨wt,mem_singleton_self _⟩)) (fun g => g i J K state)
    obtain ⟨a,am,b,bm,au,bu,ab,e⟩ :=
      t.parity U (f.sep _ _ _ state gone)
    obtain ⟨p,z,pm,zm,pu,zu,zp,edge,pi⟩ :
        ∃ p z, p ∈ smark E i J ∧ z ∈ smark E i J ∧ U p ∧ U z ∧ z ≠ p ∧
          ({p,z} : Finset V) ∈ E ∧ p ≠ i := by
      by_cases ai : a = i
      · exact ⟨b,a,bm,am,bu,au,ab,by rwa [pair_comm],ai ▸ ab.symm⟩
      exact ⟨a,b,am,bm,au,bu,ab.symm,e,ai⟩
    have new := f.switch i J K state p pm pu
    exact ⟨p,pm,pi,new,fun y hy uy sees => ⟨p,_,K,z,y,new,t.shift pm,
      mem_erase.mpr ⟨zp,smark_subset zm⟩,zu,edge,hy,uy,sees⟩⟩
  intro i J K state eq
  exact f.unavail (mem_singleton.mp (mem_inter.mp eq).2 ▸ (f.basic _ _ _ state).2.2)

theorem Family.finish (f : Family E U L w) (l : L x A B) (h : History E U (Back E U L) x A B T)
    (wt : w ∈ T) : Back E U L := f.continueFrom l h (.inl wt)

/-- A single first record may be special. If it gets hit then its two
endpoints are both seen by some available vertex of the other side. -/
theorem Family.first (f : Family E U L w) (l : L h B A) (t : Tight E h A)
    (wm : w ∈ smark E h A) :
    Back E U L ∨ ∃ y ∈ B, U y ∧ Returns E h A y := by
  by_cases ret : ∃ y ∈ B, U y ∧ Returns E h A y
  · exact .inr ret
  have s := (f.basic _ _ _ l).1
  refine .inl (f.finish l ⟨t.hole,?_,?_⟩ wm)
  · intro u um ub
    rcases mem_insert.mp (smark_subset um) with rfl|ua
    · exact (s.notMem_left ub).elim
    exact (disjoint_left.mp s.2.2.1 ub ua).elim
  · intro u um ua
    exact ⟨h,A,t,s.notMem_right,mem_erase.mpr ⟨fun e => s.notMem_right (e ▸ ua),um⟩,
      erase_subset ..,t.path_closed s.notMem_right,
      fun y hy uy sees => (ret ⟨y,(mem_sdiff.mp hy).1,uy,sees⟩).elim⟩

/-- C073 §4. Keep both paths after the redo h → k. Only k is
already touched and in position to hit the first path, so it is tested
separately. There is no degree-four assumption at r. -/
theorem Family.protected (f : Family E U L w) (s : Split E h A B)
    (ta : Tight E h A) (tb : Tight E h B)
    (km : k ∈ smark E h B) (l : L k A ((insert h B).erase k))
    (wa : w ∈ A) (hw : ({h,w} : Finset V) ∈ E)
    (rb : r ∈ (insert h B).erase k) (kr : ({k,r} : Finset V) ∈ E)
    (kw : ({k,w} : Finset V) ∉ E)
    (cover : ∀ y, ({y,w} : Finset V) ∈ E ∨ ({y,r} : Finset V) ∈ E →
      y ∈ smark E h A ∪ smark E h B) : Back E U L := by
  have wm := ta.closed hw (pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem wa))
    (mem_insert_self ..) ta.hole (show w ∈ ({h,w} : Finset V) by simp)
  have tk := tb.shift km
  have ks := smark_move_eq (E := E) (smark_subset km)
  have kn := notMem_erase k (insert h B)
  refine f.finish l ⟨mem_union_right _ km,?_,?_⟩ (mem_union_left _ wm)
  · intro u ut ua
    have um := (mem_union.mp ut).resolve_right (fun m => by
      rcases mem_insert.mp (smark_subset m) with rfl|ub
      · exact s.notMem_left ua
      exact disjoint_left.mp s.2.2.1 ua ub)
    refine ⟨h,A,ta,s.notMem_left,mem_erase.mpr ⟨fun e => s.notMem_left (e ▸ ua),um⟩,
      (erase_subset ..).trans subset_union_left,ta.path_closed s.notMem_left,?_⟩
    intro y hy _ sees
    have yw := sees.1 w wa hw
    rcases mem_insert.mp hy with rfl | hy
    · exact (kw yw).elim
    exact ((mem_sdiff.mp hy).2 (cover _ (.inl yw))).elim
  · intro u ut ub
    have um : u ∈ smark E h B := by
      rcases mem_union.mp ut with m|m
      · rcases mem_insert.mp (mem_erase.mp ub).2 with rfl|b
        · exact tb.hole
        exact (disjoint_left.mp s.2.2.1 (mem_of_smark_ne m (fun eq =>
          s.notMem_right (eq ▸ b))) b).elim
      exact m
    refine ⟨k,_,tk,kn,?_,?_,tk.path_closed kn,?_⟩
    · rw [path,ks]
      exact mem_erase.mpr ⟨(mem_erase.mp ub).1,um⟩
    · rw [path,ks]
      exact (erase_subset ..).trans subset_union_right
    intro y hy _ sees
    exact ((mem_sdiff.mp hy).2 (cover _ (.inr (sees.1 r rb kr)))).elim
end BK9.F.Walk

end

/-! ## Link -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {x y p q z : V} {A R K : Finset V}

/-- Flip one closed part to make two vertices have the same colour. -/
theorem align (cl : Closed E K R) (qk : q ∈ K) (zk : z ∉ K)
    (col : HCol (inside E R) 2) :
    ∃ c : V → ℕ, (∀ v, c v < 2) ∧
      (∀ e ∈ inside E R, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) ∧ c q = c z := by
  obtain ⟨c,hc,good⟩ := col
  by_cases eq : c q = c z
  · exact ⟨c,hc,good,eq⟩
  refine ⟨fun v => if v ∈ K then 1 - c v else c v,?_,?_,?_⟩
  · intro v
    dsimp only
    split <;> first | omega | exact hc v
  · intro e he
    obtain ⟨u,hu,v,hv,ne⟩ := good e he
    refine ⟨u,hu,v,hv,?_⟩
    by_cases hit : ∃ w ∈ e, w ∈ K
    · have sub := cl.2 e (mem_inside.mp he).1 (mem_inside.mp he).2 hit
      simp only [sub hu,sub hv,ite_true]
      have := hc u
      have := hc v
      omega
    push Not at hit
    simpa only [hit u hu,hit v hv,ite_false]
  · simp only [qk,zk,ite_true,ite_false]
    have := hc q
    have := hc z
    omega

/-- The two incidences at a tight omission have to meet the same closed
part. Only the first one is assumed ordinary. -/
theorem linked (cl : Closed E K R) (qk : q ∈ K) (xr : x ∉ R)
    (col : HCol (inside E R) 2) (fail : ¬ HCol (inside E (insert x R)) 2)
    (deg : hdeg (inside E (insert x R)) x ≤ 2) (xq : ({x,q} : Finset V) ∈ E)
    {e : Finset V} (he : e ∈ E) (sub : e ⊆ insert x R) (xe : x ∈ e) (ne : e ≠ {x,q}) :
    e ⊆ insert x K := by
  have qx : q ≠ x := fun h => xr (h ▸ cl.1 qk)
  have pair : ({x,q} : Finset V) ∈ inside E (insert x R) := mem_inside.mpr
    ⟨xq,pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem (cl.1 qk))⟩
  intro z ze
  by_contra zn
  have zx : z ≠ x := fun eq => zn (mem_insert.mpr (.inl eq))
  obtain ⟨c,hc,good,eq⟩ := align cl qk (fun zk => zn (mem_insert_of_mem zk)) col
  have delgood : ∀ e ∈ del (inside E (insert x R)) x, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
    rw [del_inside,erase_insert xr]; exact good
  apply fail
  refine hcol_of_free hc delgood (show 1 - c q < 2 by omega) ?_
  intro a ha xa
  have h := three_edges deg (mem_inside.mpr ⟨he,sub⟩) pair ha xe (by simp) xa
  have := hc q
  rcases h.resolve_left ne with rfl|rfl
  · exact ⟨z,ze,zx,by omega⟩
  exact ⟨q,by simp,qx,by omega⟩

theorem Tight.nbr (t : Tight E x A) (xa : x ∉ A) (za : z ∈ A) (xz : ({x,z} : Finset V) ∈ E) :
    z ∈ path E x A :=
  mem_erase.mpr ⟨fun eq => xa (eq ▸ za),
    t.closed xz (pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem za))
      (mem_insert_self ..) t.hole (by simp)⟩

/-- On the old path a returning hole sees only endpoints. -/
theorem Returns.only (ret : Returns E p R y) (old : Tight E p R)
    (zk : z ∈ path E p R) (yz : ({y,z} : Finset V) ∈ E) : ({p,z} : Finset V) ∈ E := by
  obtain ⟨_,B,t,kb,yb⟩ := ret
  have zm := (mem_erase.mp zk).2
  have zb := kb zk
  have ym := t.closed yz (pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem zb))
    (mem_insert_self ..) t.hole (show z ∈ ({y,z} : Finset V) by simp)
  obtain ⟨a,b,ab,az,bz,am,bm,ae,be,-⟩ := markOf_pair old.wf old.fail old.small zm
  by_contra no
  have aux : ∀ v ∈ smark E p R, ({z,v} : Finset V) ∈ inside E (insert p R) →
      v ∈ B ∧ ({z,v} : Finset V) ∈ inside E (insert y B) := by
    intro v vm ve
    have ne : v ≠ p := by
      rintro rfl
      exact no (by rw [pair_comm]; exact (mem_inside.mp ve).1)
    have vb := kb (mem_erase.mpr ⟨ne,vm⟩)
    exact ⟨vb,mem_inside.mpr ⟨(mem_inside.mp ve).1,
      pair_subset_of_mem (mem_insert_of_mem zb) (mem_insert_of_mem vb)⟩⟩
  obtain ⟨aa,ea⟩ := aux a am ae
  obtain ⟨bb,eb⟩ := aux b bm be
  have d := markOf_hdeg t.wf t.fail t.small ym
  have ey : ({z,y} : Finset V) ∈ inside E (insert y B) :=
    mem_inside.mpr ⟨by rwa [pair_comm],pair_subset_of_mem (mem_insert_of_mem zb) (mem_insert_self ..)⟩
  rcases three_edges d.le ea eb ey (by simp) (by simp) (by simp) with eq|eq|eq
  · exact ab (pair_right_eq eq az)
  · exact yb (pair_right_eq eq az ▸ aa)
  · exact yb (pair_right_eq eq bz ▸ bb)
end BK9.F.Walk

end

/-! ## Temp -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {h y w r : V} {A B C R : Finset V}

def Blocked (E : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ J K, J ∪ K = verts E → Disjoint J K → C ⊆ K →
    HCol (inside E J) 2 → ¬ HCol (inside E K) 2

/-- Hyper.Split.move with just a local obstruction. -/
theorem move (s : Split E h A B) (u : y ∈ insert h A)
    (rem : Rem (inside E (insert h A)) 2 y) : Split E y ((insert h A).erase y) B := by
  have yb : y ∉ B := fun b => (disjoint_left.mp (disjoint_insert_left.mpr
    ⟨s.notMem_right,s.2.2.1⟩)) u b
  refine ⟨?_,?_,?_,?_,s.2.2.2.2⟩
  · rw [← s.insert_union]; exact mem_union_left _ u
  · rw [← s.insert_union,erase_union_distrib,erase_eq_of_notMem yb]
  · exact (disjoint_insert_left.mpr ⟨s.notMem_right,s.2.2.1⟩).mono_left (erase_subset ..)
  · rw [← del_inside]; exact rem

theorem Blocked.right (b : Blocked E C) (s : Split E h A B) (c : C ⊆ insert h B) :
    ¬ HCol (inside E (insert h B)) 2 :=
  b A _ (by rw [union_comm,s.symm.insert_union]) (disjoint_insert_right.mpr
    ⟨s.notMem_left,s.2.2.1⟩) c s.2.2.2.1

theorem Blocked.left (b : Blocked E C) (s : Split E h A B) (c : C ⊆ B) :
    ¬ HCol (inside E (insert h A)) 2 :=
  fun a => b _ _ s.insert_union (disjoint_insert_left.mpr
    ⟨s.notMem_right,s.2.2.1⟩) c a s.2.2.2.2

/-- The temporary move to y uses no optimality and drops the pin at w. -/
theorem temporary (wf : WF E) (b : Blocked E C) (s : Split E w R B)
    (c : C ⊆ B) (yc : y ∉ C) (yb : y ∈ B) (wy : ({w,y} : Finset V) ∈ E)
    (dw : hdeg E w ≤ 4) (dy : hdeg E y ≤ 4) :
    (¬ HCol (inside E (insert w B)) 2) ∧ hdeg (inside E (insert w B)) w ≤ 2 ∧
    (¬ HCol (inside E (insert y R)) 2) ∧ hdeg (inside E (insert y R)) y ≤ 2 := by
  have upper (x : V) (J K : Finset V) (sp : Split E x J K)
      (fail : ¬ HCol (inside E (insert x J)) 2) (d : hdeg E x ≤ 4) :
      hdeg (inside E (insert x K)) x ≤ 2 := by
    have a := le_hdeg_of_rem (wf.mono (inside_subset ..)) fail sp.rem_side
    have l := sp.side_add_le wf
    omega
  have le := upper _ _ _ s (b.left s c) dw
  have fail := b.right s (c.trans (subset_insert ..))
  have y' : y ∈ insert w B := mem_insert_of_mem yb
  have rem := rem_of_edge (wf.mono (inside_subset ..)) fail s.symm.rem_side le
    (mem_inside.mpr ⟨wy,pair_subset_of_mem (mem_insert_self ..) y'⟩)
    (mem_insert_self ..) (show y ∈ ({w,y} : Finset V) by simp) (fun eq => s.notMem_right (eq ▸ yb))
  have sp := move s.symm y' rem
  have cp : C ⊆ (insert w B).erase y := fun v hv => mem_erase.mpr
    ⟨fun e => yc (e ▸ hv),mem_insert_of_mem (c hv)⟩
  exact ⟨fail,le,b.left sp.symm cp,upper _ _ _ sp (b.right sp.symm (cp.trans (subset_insert ..))) dy⟩

theorem Tight.neighbors (t : Tight E h A) {u : V} (hu : u ∈ smark E h A) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ smark E h A ∧ b ∈ smark E h A ∧
      ({u,a} : Finset V) ∈ E ∧ ({u,b} : Finset V) ∈ E ∧
      ∀ c, ({u,c} : Finset V) ∈ E → c ∈ insert h A → c = a ∨ c = b := by
  obtain ⟨a,b,ab,au,bu,am,bm,ae,be,all⟩ := markOf_pair t.wf t.fail t.small hu
  refine ⟨a,b,ab,au,bu,am,bm,(mem_inside.mp ae).1,(mem_inside.mp be).1,?_⟩
  intro c ce cm
  rcases all _ (mem_inside.mpr ⟨ce,pair_subset_of_mem (smark_subset hu) cm⟩) (by simp) with e|e
  · exact .inl (pair_right_eq e.symm au).symm
  · exact .inr (pair_right_eq e.symm bu).symm

theorem Tight.partner (t : Tight E h A) {u a : V} (hu : u ∈ smark E h A)
    (ha : ({u,a} : Finset V) ∈ E) (haA : a ∈ insert h A) :
    ∃ b, b ≠ a ∧ b ≠ u ∧ b ∈ smark E h A ∧ ({u,b} : Finset V) ∈ E ∧
      ∀ c, ({u,c} : Finset V) ∈ E → c ∈ insert h A → c = a ∨ c = b := by
  obtain ⟨p,q,pq,pu,qu,pm,qm,ep,eq,all⟩ := t.neighbors hu
  rcases all a ha haA with rfl|rfl
  · exact ⟨q,pq.symm,qu,qm,eq,all⟩
  · exact ⟨p,pq,pu,pm,ep,fun c e m => (all c e m).symm⟩
end BK9.F.Walk

end

/-! ## Immediate -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {h y w r : V} {A B C R : Finset V}

theorem exhausted (s : Split E h A B) (d : hdeg E h ≤ 4)
    (ta : Tight E h A) (tb : Tight E h B) {e : Finset V} (he : e ∈ E) (hm : h ∈ e) :
    e ⊆ smark E h A ∨ e ⊆ smark E h B := by
  let F J := (inside E (insert h J)).filter (fun g => h ∈ g)
  have two (J) (t : Tight E h J) : (F J).card = 2 := markOf_hdeg t.wf t.fail t.small t.hole
  have sub : F A ∪ F B ⊆ E.filter (fun g => h ∈ g) := by
    intro g hg
    rcases mem_union.mp hg with l|l <;>
      exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2⟩
  have dis : Disjoint (F A) (F B) := by
    rw [disjoint_left]
    intro g ga gb
    obtain ⟨i,_⟩ := mem_filter.mp ga
    have a := (mem_inside.mp i).2
    have b := (mem_inside.mp (mem_filter.mp gb).1).2
    have u : g ⊆ {h} := by
      intro v hv
      apply mem_singleton.mpr
      exact by_contra fun ne => disjoint_left.mp s.2.2.1
        ((mem_insert.mp (a hv)).resolve_left ne) ((mem_insert.mp (b hv)).resolve_left ne)
    have t := card_le_card u
    rw [card_singleton] at t
    have := ta.wf g i
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis,two A ta,two B tb]; exact d)
  have m : e ∈ F A ∪ F B := by rw [eq]; exact mem_filter.mpr ⟨he,hm⟩
  rcases mem_union.mp m with i|i
  · exact .inl (ta.closed he (mem_inside.mp (mem_filter.mp i).1).2 hm ta.hole)
  exact .inr (tb.closed he (mem_inside.mp (mem_filter.mp i).1).2 hm tb.hole)

/-- C073 §4 immediate return, including the temporary state which need
not be optimal and does not preserve the placement of w. -/
theorem immediate (wf : WF E) (b : Blocked E C) (s : Split E h A B)
    (ta : Tight E h A) (tb : Tight E h B)
    (wa : w ∈ A) (hw : ({h,w} : Finset V) ∈ E)
    (cb : C ⊆ B) (yc : y ∉ C) (yb : y ∈ B) (ret : Returns E h A y)
    (dh : hdeg E h ≤ 4) (dw : hdeg E w ≤ 4) (dy : hdeg E y ≤ 4)
    (rb : r ∈ B) (ry : r ≠ y) (wr : ({w,r} : Finset V) ∈ E) :
    ({h,y} : Finset V) ∈ E ∧ r ∈ smark E h B := by
  let J := (insert h A).erase w
  have wm := (mem_erase.mp (ta.nbr s.notMem_left wa hw)).2
  have sw : Split E w J B := move s (smark_subset wm) ((mem_markOf ta.wf ta.fail).mp wm)
  have tw := ta.shift wm
  have yw := ret.1 _ wa hw
  have wy : ({w,y} : Finset V) ∈ E := by rwa [pair_comm]
  obtain ⟨fw,ew,fy,ey⟩ := temporary wf b sw cb yc yb wy dw dy
  obtain ⟨q,qw,qh,qm,hq,nbr⟩ := ta.partner ta.hole hw (mem_insert_of_mem wa)
  have qa := mem_of_smark_ne qm qh
  have yq := ret.1 _ qa hq
  have qj : q ∈ path E w J := by
    unfold J path
    rw [smark_move_eq (smark_subset wm)]
    exact mem_erase.mpr ⟨qw,qm⟩
  have yj : y ∉ J := fun v => disjoint_left.mp sw.2.2.1 v yb
  let F := inside E (insert y J)
  have col : HCol (inside E J) 2 := sw.2.2.2.1
  have rem : Rem F 2 y := by unfold F Rem; rw [del_inside,erase_insert yj]; exact col
  have size : hdeg F y = 2 := le_antisymm ey (le_hdeg_of_rem (wf.mono (inside_subset ..)) fy rem)
  obtain ⟨e,he,en⟩ := exists_mem_ne (show 1 < (F.filter fun e => y ∈ e).card from
    Nat.lt_of_lt_of_eq (by decide : 1 < 2) size.symm) ({y,q} : Finset V)
  obtain ⟨i,ye⟩ := mem_filter.mp he
  obtain ⟨ee,ej⟩ := mem_inside.mp i
  have ek := linked (tw.path_closed sw.notMem_left) qj yj col fy ey yq ee ej ye en
  have hy : ({h,y} : Finset V) ∈ E := by
    by_cases eh : h ∈ e
    · have ord : e.card = 2 := by
        rcases exhausted s dh ta tb ee eh with a|a
        · exact markOf_ordinary ta.wf ta.fail ta.small (mem_inside.mpr ⟨ee,a.trans smark_subset⟩)
            eh ta.hole
        exact markOf_ordinary tb.wf tb.fail tb.small (mem_inside.mpr ⟨ee,a.trans smark_subset⟩)
          eh tb.hole
      have ne : h ≠ y := fun eq => s.notMem_right (eq.symm ▸ yb)
      have eq := eq_of_subset_of_card_le (pair_subset_of_mem eh ye) (by rw [ord]; simp [ne])
      rwa [eq]
    have sub : e ⊆ insert y (path E h A) := by
      intro z hz
      rcases mem_insert.mp (ek hz) with eq|zk
      · exact mem_insert.mpr (.inl eq)
      change z ∈ (smark E w ((insert h A).erase w)).erase w at zk
      rw [smark_move_eq (smark_subset wm)] at zk
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => eh (eq ▸ hz),(mem_erase.mp zk).2⟩)
    obtain ⟨D,td,kd,-⟩ := ret.2
    have ord := markOf_ordinary td.wf td.fail td.small
      (mem_inside.mpr ⟨ee,sub.trans (insert_subset_insert _ kd)⟩) ye td.hole
    obtain ⟨z,zy,rfl⟩ := eq_pair_of_card_two ord ye
    have zk := (mem_insert.mp (sub (by simp : z ∈ ({y,z} : Finset V)))).resolve_left zy
    have hz := ret.only ta zk ee
    rcases nbr z hz (smark_subset (mem_erase.mp zk).2) with rfl|rfl
    · exact (sw.notMem_left ((mem_insert.mp (ej (by simp : z ∈ ({y,z} : Finset V)))).resolve_left zy)).elim
    exact (en rfl).elim
  have yk := tb.nbr s.notMem_right yb hy
  have rc := linked (tb.path_closed s.notMem_right) yk sw.notMem_right s.2.2.2.2 fw ew wy wr
    (pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem rb)) (mem_insert_self ..)
    (fun e => ry (pair_right_eq e (fun eq => sw.notMem_right (eq ▸ rb))))
  have rk := (mem_insert.mp (rc (by simp : r ∈ ({w,r} : Finset V)))).resolve_left
    (fun eq => sw.notMem_right (eq ▸ rb))
  exact ⟨hy,(mem_erase.mp rk).2⟩
end BK9.F.Walk

end

/-! ## Redo -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {L : V → Finset V → Finset V → Prop}
  {h y w r : V} {A B C : Finset V}

theorem packed {N : Finset V} (d : hdeg E w ≤ N.card) (wn : w ∉ N)
    (all : ∀ u ∈ N, ({w,u} : Finset V) ∈ E) {u : V} (uw : ({u,w} : Finset V) ∈ E) :
    u ∈ N := by
  let f := fun i => ({w,i} : Finset V)
  have inj : Set.InjOn f ↑N := fun a ha _ _ e => pair_right_eq e (fun h => wn (h ▸ ha))
  have sub : N.image f ⊆ E.filter (fun e => w ∈ e) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨all i hi,mem_insert_self ..⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj]; exact d)
  rw [pair_comm] at uw
  have fu : f u ∈ N.image f := by rw [eq]; exact mem_filter.mpr ⟨uw,by simp [f]⟩
  obtain ⟨v,hv,e⟩ := mem_image.mp fu
  exact pair_right_eq e (fun he => wn (he ▸ hv)) ▸ hv

/-- C073 §4. Starting at the exceptional departure h next to w, either
the first run succeeds, or the temporary test supplies the redo. -/
theorem Family.redo (f : Family E U L w) (wf : WF E) (b : Blocked E C)
    (l : L h B A) (ta : Tight E h A)
    (wa : w ∈ A) (hw : ({h,w} : Finset V) ∈ E)
    (cb : C ⊆ B) (rc : r ∈ C) (wr : ({w,r} : Finset V) ∈ E)
    (low : ∀ i, U i → i ∉ C ∧ hdeg E i ≤ 4) (dw : hdeg E w ≤ 4) (dr : hdeg E r ≤ 3)
    (avail : ∀ i ∈ smark E h B, ({r,i} : Finset V) ∈ E → U i)
    (noTri : ∀ y ∈ B, y ≠ r → ({w,y} : Finset V) ∈ E → ({h,y} : Finset V) ∈ E →
      ({r,h} : Finset V) ∈ E → ({r,y} : Finset V) ∉ E) : Back E U L := by
  obtain ⟨sp,tb,uh⟩ := f.basic _ _ _ l
  have s := sp.symm
  have wm := (mem_erase.mp (ta.nbr s.notMem_left wa hw)).2
  rcases f.first l ta wm with done|⟨y,yb,uy,ret⟩
  · exact done
  have rb := cb rc
  have ry : r ≠ y := fun e => (low _ uy).1 (e ▸ rc)
  have wy : ({w,y} : Finset V) ∈ E := by rw [pair_comm]; exact ret.1 _ wa hw
  obtain ⟨hy,rm⟩ := immediate wf b s ta tb wa hw cb (low _ uy).1 yb ret
    (low _ uh).2 dw (low _ uy).2 rb ry wr
  have ym := (mem_erase.mp (tb.nbr s.notMem_right yb hy)).2
  have wo : w ∉ insert h B := by
    rw [mem_insert,not_or]
    exact ⟨fun e => s.notMem_left (e ▸ wa),disjoint_left.mp s.2.2.1 wa⟩
  have away : ∀ v ∈ smark E h B, v ≠ w := fun v m e => wo (e ▸ smark_subset m)
  obtain ⟨a,d,ad,ar,dr',am,dm,ra,rd,_⟩ := tb.neighbors rm
  obtain ⟨k,km,kr,kh,ky,rk⟩ : ∃ k ∈ smark E h B, k ≠ r ∧ k ≠ h ∧ k ≠ y ∧
      ({r,k} : Finset V) ∈ E := by
    by_cases ah : a = h
    · subst a
      exact ⟨d,dm,dr',ad.symm,fun eq => noTri y yb ry.symm wy hy ra (eq ▸ rd),rd⟩
    by_cases ay : a = y
    · subst a
      exact ⟨d,dm,dr',fun eq => noTri y yb ry.symm wy hy (eq ▸ rd) ra,ad.symm,rd⟩
    exact ⟨a,am,ar,ah,ay,ra⟩
  have kb := mem_of_smark_ne km kh
  have ra' : r ∉ A := fun m => disjoint_left.mp s.2.2.1 m rb
  have ya : y ∉ A := fun m => disjoint_left.mp s.2.2.1 m yb
  have wa' : ∀ u ∈ smark E h A, u ∉ B := by
    intro u m ub
    exact disjoint_left.mp s.2.2.1 (mem_of_smark_ne m (fun eq => sp.notMem_left (eq ▸ ub))) ub
  obtain ⟨i,j,ij,iw,jw,im,jm,wi,wj,_⟩ := ta.neighbors wm
  have fullw : ∀ v, ({v,w} : Finset V) ∈ E → v ∈ ({i,j,r,y} : Finset V) := by
    intro v vw
    have ir : i ≠ r := fun eq => wa' i im (eq.symm ▸ rb)
    have iy : i ≠ y := fun eq => wa' i im (eq.symm ▸ yb)
    have jr : j ≠ r := fun eq => wa' j jm (eq.symm ▸ rb)
    have jy : j ≠ y := fun eq => wa' j jm (eq.symm ▸ yb)
    apply packed (w := w) _ _ _ vw
    · simpa [ij,ir,iy,jr,jy,ry] using dw
    · simp [iw.symm,jw.symm,(away _ rm).symm,(away _ ym).symm]
    · intro u m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl <;> assumption
  have fullr : ∀ v, ({v,r} : Finset V) ∈ E → v ∈ ({a,d,w} : Finset V) := by
    intro v vr
    apply packed (w := r) _ _ _ vr
    · simpa [ad,away a am,away d dm] using dr
    · simp [ar.symm,dr'.symm,away _ rm]
    · intro u m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ra
      · exact rd
      · rwa [pair_comm]
  refine f.protected s ta tb km (f.switch _ _ _ l _ km (avail _ km rk)) wa hw
    (mem_erase.mpr ⟨kr.symm,mem_insert_of_mem rb⟩) (by rwa [pair_comm]) ?_ ?_
  · intro kw
    have m := fullw k kw
    simp only [mem_insert,mem_singleton] at m
    rcases m with e|e|e|e
    · exact wa' i im (e ▸ kb)
    · exact wa' j jm (e ▸ kb)
    · exact kr e
    exact ky e
  · intro v hit
    rcases hit with vw|vr
    · have m := fullw v vw
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl <;> simp [im,jm,rm,ym]
    · have m := fullr v vr
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp [am,dm,wm]
end BK9.F.Walk

end

/-! ## Run -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {L : V → Finset V → Finset V → Prop}
  {h y w r : V} {A B C : Finset V}

theorem Family.flip (f : Family E U L w) (l : L h A B) : L h B A := by
  obtain ⟨s,t,u⟩ := f.basic _ _ _ l
  have m := f.switch _ _ _ l _ t.hole u
  rwa [erase_insert s.notMem_left] at m

/-- At fixed X and fixed physical palettes. C includes r and all
required contacts. The relation L can include both orders of the sides. -/
structure Pins (E : Finset (Finset V)) (U : V → Prop)
    (L : V → Finset V → Finset V → Prop) (w r : V) (C : Finset V) : Prop where
  wf : WF E
  blocked : Blocked E C
  pin : ∀ x A B, L x B A → w ∈ A → C ⊆ B
  rc : r ∈ C
  wr : ({w,r} : Finset V) ∈ E
  low : ∀ i, U i → i ∉ C ∧ hdeg E i ≤ 4
  dw : ∀ i J K, L i J K → w ∈ smark E i J → hdeg E w ≤ 4
  dr : hdeg E r ≤ 3
  shades : ∃ c : V → ℕ, (∀ i, c i < 2) ∧
    ∀ i j, ({r,i} : Finset V) ∈ E → ({r,j} : Finset V) ∈ E → ({i,j} : Finset V) ∈ E → c i ≠ c j

def Separated (E : Finset (Finset V)) (U : V → Prop) (w x : V) (A : Finset V) : Prop :=
  ∀ u ∈ smark E x A, ∀ v ∈ smark E x A, u ≠ v → ({u,v} : Finset V) ∈ E →
    (U u ∨ u = w) ∨ (U v ∨ v = w)

theorem start (t : Tight E h A) (sep : Separated E U w h A) :
    ∃ p ∈ smark E h A, ∃ z ∈ smark E h A, U p ∧ (U z ∨ z = w) ∧
      p ≠ z ∧ ({p,z} : Finset V) ∈ E := by
  obtain ⟨i,im,j,jm,iu,ju,ij,edge⟩ := t.parity (fun i => U i ∨ i = w) sep
  rcases iu with i'|rfl
  · exact ⟨i,im,j,jm,i',ju,ij,edge⟩
  exact ⟨j,jm,_,im,ju.resolve_right ij.symm,Or.inr rfl,ij.symm,by rwa [pair_comm]⟩

theorem Family.run (f : Family E U L w) (pins : Pins E U L w r C)
    (sep : ∀ i J K, L i J K → Separated E U w i J)
    (seed : ∃ x A B, L x A B) : Back E U L := by
  by_cases through : ∃ i J K, L i J K ∧ w ∈ smark E i J
  · obtain ⟨i,J,K,l,wm⟩ := through
    have t := (f.basic _ _ _ l).2.1
    obtain ⟨p,pm,z,zm,u,uz,pz,e⟩ := start t (sep _ _ _ l)
    have l' := f.switch _ _ _ l _ pm u
    have t' := t.shift pm
    have wm' : w ∈ smark E p ((insert i J).erase p) := by
      rwa [smark_move_eq (smark_subset pm)]
    rcases uz with uz|rfl
    · rcases f.first l' t' wm' with done|⟨y,yk,uy,ret⟩
      · exact done
      exact ⟨p,_,K,z,y,l',t',mem_erase.mpr ⟨pz.symm,smark_subset zm⟩,uz,e,yk,uy,ret⟩
    have wa := mem_erase.mpr ⟨pz.symm,smark_subset zm⟩
    have cb := pins.pin _ _ _ l' wa
    refine f.redo pins.wf pins.blocked l' t' wa e cb pins.rc pins.wr pins.low (pins.dw _ _ _ l wm) pins.dr ?_ ?_
    · intro j jm rj
      have m := (f.basic _ _ _ l').2.1
      have rne : r ≠ j := by
        rintro rfl
        have small := pins.wf _ rj
        simp at small
      have rm := m.closed rj (pair_subset_of_mem (mem_insert_of_mem (cb pins.rc))
        (smark_subset jm)) (by simp) jm (mem_insert_self ..)
      have wo : z ∉ smark E p K := by
        intro m'
        exact (disjoint_left.mp (f.basic _ _ _ l').1.2.2.1
          (mem_of_smark_ne m' pz.symm) wa)
      exact (f.sep _ _ _ l' wo _ rm _ jm rne rj).resolve_left
        (fun ur => (pins.low _ ur).1 pins.rc)
    · intro y _ _ wy py rp ry
      obtain ⟨c,cc,ok⟩ := pins.shades
      have rw' : ({r,z} : Finset V) ∈ E := by rw [pair_comm]; exact pins.wr
      have n₁ := ok p _ rp rw' e
      have n₂ := ok _ y rw' ry wy
      have n₃ := ok p y rp ry py
      have := cc p
      have := cc z
      have := cc y
      omega
  push Not at through
  obtain ⟨x,A,B,l⟩ := seed
  have s := (f.basic _ _ _ l).1
  refine f.continueFrom l (T := {x}) ⟨mem_singleton_self _,?_,?_⟩ (.inr through)
  · intro i hi ia
    exact (s.notMem_left (mem_singleton.mp hi ▸ ia)).elim
  · intro i hi ib
    exact (s.notMem_right (mem_singleton.mp hi ▸ ib)).elim
end BK9.F.Walk

end

/-! ## Corner -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {L : V → Finset V → Finset V → Prop}
  {h y w z q t : V} {A B : Finset V}

theorem Family.across (f : Family E U L w) (l : L h A B)
    (za : z ∈ A) (uz : U z) (hz : ({h,z} : Finset V) ∈ E)
    (yb : y ∈ B) (hy : ({h,y} : Finset V) ∈ E) (zy : ({z,y} : Finset V) ∈ E) :
    Sees E h B z := by
  obtain ⟨s,ta,_⟩ := f.basic _ _ _ l
  have tb := (f.basic _ _ _ (f.flip l)).2.1
  have zm := (mem_erase.mp (ta.nbr s.notMem_left za hz)).2
  have tz := (f.basic _ _ _ (f.switch _ _ _ l z zm uz)).2.1
  have zb := disjoint_left.mp s.2.2.1 za
  exact hit tb tz s.notMem_right (tb.path_closed s.notMem_right)
    (mem_erase.mp (tz.nbr zb yb zy)).2 (tb.nbr s.notMem_right yb hy)

/-- C015 §4. The two moves h → z → y make a new hit, so both
cross edges follow from the two directions of the hit test. -/
theorem Family.corner (f : Family E U L w) (l : L h A B)
    (za : z ∈ A) (uz : U z) (hz : ({h,z} : Finset V) ∈ E)
    (qa : q ∈ A) (qz : q ≠ z) (hq : ({h,q} : Finset V) ∈ E)
    (yb : y ∈ B) (uy : U y) (yz : ({y,z} : Finset V) ∈ E) (yq : ({y,q} : Finset V) ∈ E) :
    ({h,y} : Finset V) ∈ E ∧ ({z,q} : Finset V) ∈ E := by
  obtain ⟨s,ta,_⟩ := f.basic _ _ _ l
  have zm := (mem_erase.mp (ta.nbr s.notMem_left za hz)).2
  have seq := f.switch _ _ _ l z zm uz
  obtain ⟨s',tb,_⟩ := f.basic _ _ _ seq
  have zy : ({z,y} : Finset V) ∈ E := by rwa [pair_comm]
  have ym := (mem_erase.mp (tb.nbr s'.notMem_left yb zy)).2
  obtain ⟨s'',ty,_⟩ := f.basic _ _ _ (f.switch _ _ _ seq y ym uy)
  have tz := ta.shift zm
  have qk : q ∈ path E z ((insert h A).erase z) := by
    rw [path,smark_move_eq (smark_subset zm)]
    exact mem_erase.mpr ⟨qz,(mem_erase.mp (ta.nbr s.notMem_left qa hq)).2⟩
  have cl := tz.path_closed s'.notMem_right
  have see := hit tz ty s'.notMem_right cl
    (mem_erase.mp (ty.nbr s''.notMem_left (cl.1 qk) yq)).2 qk
  have ret : Returns E z ((insert h A).erase z) y := ⟨see,_,ty,cl.1,s''.notMem_left⟩
  have h' := mem_erase.mpr ⟨show h ≠ z from fun eq => s.notMem_left (eq.symm ▸ za),
    mem_insert_self h A⟩
  exact ⟨by rw [pair_comm]; exact see h h' (by rwa [pair_comm]),ret.only tz qk yq⟩

structure Twin (E : Finset (Finset V)) (U : V → Prop) (L : V → Finset V → Finset V → Prop)
    (h : V) (A B : Finset V) (z y q t : V) : Prop where
  state : L h A B
  za : z ∈ A
  qa : q ∈ A
  yb : y ∈ B
  tb : t ∈ B
  qz : q ≠ z
  ty : t ≠ y
  uz : U z
  uy : U y
  hz : ({h,z} : Finset V) ∈ E
  hy : ({h,y} : Finset V) ∈ E
  hq : ({h,q} : Finset V) ∈ E
  ht : ({h,t} : Finset V) ∈ E
  zy : ({z,y} : Finset V) ∈ E
  zq : ({z,q} : Finset V) ∈ E
  zt : ({z,t} : Finset V) ∈ E
  yq : ({y,q} : Finset V) ∈ E
  yt : ({y,t} : Finset V) ∈ E

theorem Twin.symm (a : Twin E U L h A B z y q t) (f : Family E U L w) :
    Twin E U L h B A y z t q :=
  ⟨f.flip a.state,a.yb,a.tb,a.za,a.qa,a.ty,a.qz,a.uy,a.uz,a.hy,a.hz,a.ht,a.hq,
    by rw [pair_comm]; exact a.zy,a.yt,a.yq,a.zt,a.zq⟩

theorem Family.twin (f : Family E U L w) (back : Back E U L) :
    ∃ h A B z y q t, Twin E U L h A B z y q t := by
  obtain ⟨h,A,B,z,y,l,ta,za,uz,hz,yb,uy,ret⟩ := back
  obtain ⟨s,tb,_⟩ := f.basic _ _ _ l
  obtain ⟨q,qz,qh,qm,hq,-⟩ := ta.partner ta.hole hz (mem_insert_of_mem za)
  have qa := mem_of_smark_ne qm qh
  have yz := ret.1 _ za hz
  have zy : ({z,y} : Finset V) ∈ E := by rwa [pair_comm]
  have yq := ret.1 _ qa hq
  obtain ⟨hy,zq⟩ := f.corner (f.flip l) za uz hz qa qz hq yb uy yz yq
  obtain ⟨t,ty,th,tm,ht,-⟩ := tb.partner tb.hole hy (mem_insert_of_mem yb)
  have bt := mem_of_smark_ne tm th
  have zt := f.across (f.flip l) za uz hz yb hy zy t bt ht
  have yt := (f.corner l yb uy hy bt ty ht za uz zy zt).2
  exact ⟨h,A,B,z,y,q,t,f.flip l,za,qa,yb,bt,qz,ty,uz,uy,hz,hy,hq,ht,zy,zq,zt,yq,yt⟩
end BK9.F.Walk

end

/-! ## Tips -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
  {U : V → Prop} {L : V → Finset V → Finset V → Prop}
  {h y w z q t r : V} {A B C : Finset V}

theorem Tight.triangle (b : Tight E h B) (hb : h ∉ B) (yb : y ∈ B) (tb : t ∈ B)
    (hy : ({h,y} : Finset V) ∈ E) (ht : ({h,t} : Finset V) ∈ E)
    (yt : ({y,t} : Finset V) ∈ E) : Closed E {y,t} B := by
  have local' : ∀ i ∈ B, ∀ j ∈ B, ({h,i} : Finset V) ∈ E → ({i,j} : Finset V) ∈ E →
      ∀ e ∈ E, e ⊆ B → i ∈ e → e = {i,j} := by
    intro i ib j jb hi ij e he eb ie
    have im := (mem_erase.mp (b.nbr hb ib hi)).2
    have d := markOf_hdeg b.wf b.fail b.small im
    have a : ({h,i} : Finset V) ∈ inside E (insert h B) :=
      mem_inside.mpr ⟨hi,pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem ib)⟩
    have c : ({i,j} : Finset V) ∈ inside E (insert h B) :=
      mem_inside.mpr ⟨ij,(pair_subset_of_mem ib jb).trans (subset_insert ..)⟩
    have m : e ∈ inside E (insert h B) := mem_inside.mpr ⟨he,eb.trans (subset_insert ..)⟩
    rcases three_edges d.le m c a ie (by simp) (by simp) with eq|eq|eq
    · exact eq
    · exact (hb (eb (eq.symm ▸ mem_insert_self h _))).elim
    · exact (hb ((pair_subset_of_mem ib jb) (eq.symm ▸ mem_insert_self h _))).elim
  refine ⟨pair_subset_of_mem yb tb,?_⟩
  rintro e he eb ⟨v,ve,m⟩
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · rw [local' _ yb _ tb hy yt e he eb ve]
  · rw [local' _ tb _ yb ht (by rwa [pair_comm]) e he eb ve,pair_comm]

theorem Twin.not_r (a : Twin E U L h A B z y q t) (f : Family E U L w)
    (pins : Pins E U L w r C) : q ≠ r := by
  obtain ⟨s,_,uh⟩ := f.basic _ _ _ a.state
  intro eq
  subst q
  have outside : ∀ i, U i → r ≠ i := fun i u e => (pins.low i u).1 (e ▸ pins.rc)
  have hz : h ≠ z := fun e => s.notMem_left (e.symm ▸ a.za)
  have hy : h ≠ y := fun e => s.notMem_right (e.symm ▸ a.yb)
  have zy : z ≠ y := fun e => disjoint_left.mp s.2.2.1 a.za (e.symm ▸ a.yb)
  have wm : w ∈ ({h,z,y} : Finset V) := by
    apply packed _ _ _ pins.wr
    · simpa [hz,hy,zy] using pins.dr
    · simp [outside _ uh,outside _ a.uz,outside _ a.uy]
    · intro i im
      simp only [mem_insert,mem_singleton] at im
      rw [pair_comm]
      rcases im with rfl|rfl|rfl
      · exact a.hq
      · exact a.zq
      · exact a.yq
  apply f.unavail
  simp only [mem_insert,mem_singleton] at wm
  rcases wm with rfl|rfl|rfl
  · exact uh
  · exact a.uz
  · exact a.uy

/-- Forbidding the contacts as holes is needed just on these marks. -/
def Clear (E : Finset (Finset V)) (L : V → Finset V → Finset V → Prop) (C : Finset V) (r : V) : Prop :=
  ∀ h A B, L h A B → ∀ v ∈ smark E h A, v ∈ C → v = r

theorem Twin.tip (a : Twin E U L h A B z y q t) (f : Family E U L w)
    (pins : Pins E U L w r C) (clear : Clear E L C r) (d : hdeg E q ≤ 4) :
    q ≠ w ∧ ({q,t} : Finset V) ∈ E := by
  obtain ⟨s,ta,uh⟩ := f.basic _ _ _ a.state
  have tb := (f.basic _ _ _ (f.flip a.state)).2.1
  have qm := (mem_erase.mp (ta.nbr s.notMem_left a.qa a.hq)).2
  have qc : q ∉ C := fun c => a.not_r f pins (clear _ _ _ a.state q qm c)
  have sp := move s (smark_subset qm) ((mem_markOf ta.wf ta.fail).mp qm)
  have tq := ta.shift qm
  have fail : ¬ HCol (inside E (insert q B)) 2 := by
    have wv : w ∈ verts E := mem_verts.mpr ⟨_,pins.wr,mem_insert_self ..⟩
    rw [← s.insert_union] at wv
    rcases mem_union.mp wv with wa|wb
    · have m := (mem_insert.mp wa).resolve_left (fun eq => f.unavail (eq.symm ▸ uh))
      exact pins.blocked.right sp ((pins.pin _ _ _ (f.flip a.state) m).trans (subset_insert ..))
    exact pins.blocked.left sp.symm fun _ i => mem_erase.mpr
      ⟨fun e => qc (e ▸ i),mem_insert_of_mem (pins.pin _ _ _ a.state wb i)⟩
  have le : hdeg (inside E (insert q B)) q ≤ 2 := by
    have l := sp.side_add_le pins.wf
    have u := markOf_hdeg tq.wf tq.fail tq.small tq.hole
    omega
  have cl := tb.triangle s.notMem_right a.yb a.tb a.hy a.ht a.yt
  have qy : ({q,y} : Finset V) ∈ E := by rw [pair_comm]; exact a.yq
  have link {e : Finset V} := linked (e := e) cl (mem_insert_self y _) sp.notMem_right s.2.2.2.2 fail le qy
  constructor
  · intro eq
    subst q
    have rb := pins.pin _ _ _ (f.flip a.state) a.qa pins.rc
    have ry : r ≠ y := fun e => (pins.low y a.uy).1 (e ▸ pins.rc)
    have rw' : r ≠ w := fun e => sp.notMem_right (e ▸ rb)
    have rt := (a.symm f).not_r f pins
    have m := link pins.wr (pair_subset_of_mem (mem_insert_self ..) (mem_insert_of_mem rb))
      (mem_insert_self ..) (fun e => ry (pair_right_eq e rw')) (by simp : r ∈ ({w,r} : Finset V))
    simp [rw',ry,rt.symm] at m
  · by_contra no
    obtain ⟨c,hc,good⟩ := sp.symm.rem_side
    apply fail
    refine hcol_of_free hc good (show 1 - c y < 2 by omega) ?_
    intro e he qe
    have ye : y ∈ e := by
      by_contra yn
      obtain ⟨ee,sub⟩ := mem_inside.mp he
      have small := link ee sub qe (fun eq => yn (eq.symm ▸ (by simp : y ∈ ({q,y} : Finset V))))
      have pair : e ⊆ ({q,t} : Finset V) := by
        intro i m
        have j := small m
        simp only [mem_insert,mem_singleton] at j ⊢
        exact j.imp_right (fun dis => dis.resolve_left (fun eq => yn (eq ▸ m)))
      have eq := eq_of_subset_of_card_le pair (by
        have := pins.wf _ ee
        exact (card_insert_le ..).trans (by rw [card_singleton]; omega))
      exact no (eq ▸ ee)
    exact ⟨y,ye,fun eq => sp.notMem_right (eq ▸ a.yb),by have := hc y; omega⟩
end BK9.F.Walk

end
