import ReverseHall
import TwoGroups

/-! # Paired requests across the edge of a recolouring

When both groups meet the set being recoloured we can use the path
or fork. When just one meets it we get only one arrow, but may take
account of the prescribed colours on the other group.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} {H Y X : Finset V}
    {R : T × Bool → Finset V} {good : T → (V → ℕ) → Prop}

def Live (U Y : Finset V) := ∃ x ∈ Y, x ∈ U

def SplitColours (Q : Finset V) (d : V → ℕ) := ∃ x ∈ Q, ∃ y ∈ Q, d x ≠ d y

def Single (G : SimpleGraph V) (H Y : Finset V) (c : V → ℕ)
    (x : V) (ok : (V → ℕ) → Prop) :=
  ∃ Q ⊆ H, x ∈ Q ∧ 2 ≤ Q.card ∧ (Q ⊆ Y → Q.card = 2 → CliqueOn G Q) ∧
    ∀ d : V → ℕ, (∀ v ∈ H, d v < 4) → (∀ v ∈ H \ Y, d v = c v) → SplitColours Q d → ok d

structure Tests (G : SimpleGraph V) (H : Finset V)
    (R : T × Bool → Finset V) (good : T → (V → ℕ) → Prop) : Prop where
  inc : ∀ p, R p ⊆ H
  apart : ∀ t, Disjoint (R (t,false)) (R (t,true))
  both : ∀ t, ∀ x ∈ R (t,false), ∀ y ∈ R (t,true), Can H x y (good t)
  one : ∀ Y ⊆ H, ∀ c : V → ℕ, ∀ t i, ¬ Live (R (t,!i)) Y →
    ∀ x ∈ R (t,i), Single G H Y c x (good t)

variable [Fintype V] [Fintype T]

theorem Tests.recolour (tests : Tests G H R good)
    (base : ∀ W ⊆ H, W.card = 5 → ¬ CliqueOn G W) (sub : Y ⊆ H)
    (f : ↥(touched R Y) → V × Bool) (inj : Function.Injective f)
    (hit : ∀ e, (f e).1 ∈ R e.val ∩ Y)
    (c : V → ℕ) (pre : ∀ x ∈ H \ Y, c x < 4) :
    ∃ d : V → ℕ, (∀ x ∈ H \ Y, d x = c x) ∧ (∀ x ∈ H, d x < 4) ∧
      ∀ t i, Live (R (t,i)) Y → good t d := by
  classical
  let E := {e : ↥(touched R Y) // ¬Live (R (e.val.1,!e.val.2)) Y}
  let B := {t : T // ∀ i, Live (R (t,i)) Y}
  let ticket (p : B × Bool) : ↥(touched R Y) := ⟨(p.1.val,p.2),touches.mpr (p.1.property p.2)⟩
  let x (p : B × Bool) := (f (ticket p)).1
  have mem (p : B × Bool) : x p ∈ R (p.1.val,p.2) := (mem_inter.mp (hit (ticket p))).1
  have each (e : E) : Single G H Y c (f e.val).1 (good e.val.val.1) :=
    tests.one Y sub c _ _ e.property _ (mem_inter.mp (hit e.val)).1
  choose Q inc tail large rigid solve using each
  let r : Booking (n := 0) Q (fun _ : B => fun _ => H) :=
    ⟨fun e => f e.val,tail,fun _ _ eq => Subtype.ext (inj eq),
      fun _ i => if i then 1 else 0,fun _ i k => by cases i <;> cases k <;> decide,
      fun p => f (ticket p),fun p => tests.inc _ (mem p),
      fun _ _ eq => Prod.ext (Subtype.ext (congrArg (fun z => z.val.1) (inj eq)))
        (congrArg (fun z => z.val.2) (inj eq)),by
        intro e p eq
        have h := e.property
        rw [inj eq] at h
        exact h (p.1.property _)⟩
  have free : RigidFree Y Q := by
    intro W s k
    by_contra! all
    apply base W (s.trans sub) k
    intro a i b j n
    have u := insert_subset i (singleton_subset_iff.mpr j)
    obtain ⟨e,l⟩ := all {a,b} (mem_powersetCard.mpr ⟨u,card_pair n⟩)
    have cl := rigid e (l.le.trans (u.trans s)) (by rw [l,card_pair n])
    rw [l] at cl
    exact cl _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)) n
  obtain ⟨a,p,h⟩ := r.aim large free
  have idle (s : V × Bool) (i : s.1 ∈ H \ Y) : a s = s.1 := by
    apply p.2
    rintro ⟨e,rfl⟩
    exact (mem_sdiff.mp i).2 (mem_inter.mp (hit e.val)).2
  have none (W) (ws : W ⊆ H) (k : W.card = 5) (cl : CliqueOn (graph a) W) : False := by
    have w : Five a W := ⟨k,cl⟩
    apply h W _ w
    intro z m
    by_contra n
    exact (w.inside (e := (z,false)) m).2 (idle _ (mem_sdiff.mpr ⟨ws m,n⟩)).symm
  choose mode u hu v hv ne ux uy vx vy win using
    fun t : B => tests.both t.val _ (mem (t,false)) _ (mem (t,true))
  obtain ⟨L,l,z,fix⟩ := r.build p (fun j => if j.2 then v j.1 else u j.1) H
  obtain ⟨d,keep,k,proper,all⟩ := L.solve mode sdiff_subset pre
    (by rw [fix];exact idle) (fun j q => (mem_sdiff.mp q).2 (by rw [l];exact (mem_inter.mp (hit (ticket j))).2))
    none (fun j m i => by rw [z];cases i;exact (ne j m).symm;exact ne j m)
    (fun j i b => by rw [l,z];cases i <;> cases b <;> first | exact ux j | exact uy j | exact vx j | exact vy j)
    (fun j e => Finset.disjoint_left.mp (tests.apart j.val) (mem (j,false))
      (by rw [l] at e;change x (j,false) = x (j,true) at e;rw [e];exact mem (j,true)))
    (fun j i => by rw [l];exact tests.inc _ (mem (j,i))) (fun j i => by rw [z];cases i;exact hu j;exact hv j)
  refine ⟨d,keep,k,fun t i active => ?_⟩
  by_cases o : Live (R (t,!i)) Y
  · let j : B := ⟨t,fun b => by
      cases i <;> cases b <;> first | exact active | exact o⟩
    apply win j d k
    have w := all j
    rw [l,z] at w
    exact w
  let e : E := ⟨⟨(t,i),touches.mpr active⟩,o⟩
  obtain ⟨m,n⟩ := p.1 e
  exact solve e d k keep ⟨_,tail e,_,m,proper _ (inc _ (tail e)) _ (inc _ m)
    ⟨n.symm,.inl ⟨(r.old e).2,rfl⟩⟩⟩

end ThreeEdges.Slots

namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H A B Y U : Finset V}
  {ok : (V → ℕ) → Prop}

/-- One group is fixed. If it sees both colours, the mate of x
determines which of them x would have to receive. If it sees only
one, the entire moving group would have to agree. -/
theorem one_side (a : A ⊆ H) (b : B ⊆ H) (sep : Disjoint A B)
    (size : 3 ≤ A.card) (off : ¬Live B Y)
    (blocked : ∀ d : V → ℕ, (∀ v ∈ H, d v < 4) → ¬ok d →
      ∃ M : Finset ℕ, M.card = 2 ∧ (∀ z ∈ B, d z ∈ M) ∧
        ∀ x ∈ A, d x ∈ M)
    (mate : ∀ x ∈ A, ∃ z ∈ B, ∀ d : V → ℕ, (∀ v ∈ H, d v < 4) → ¬ok d → d x ≠ d z)
    (c : V → ℕ) (x : V) (hx : x ∈ A) : Single G H Y c x ok := by
  have fixed {y} (h : y ∈ B) : y ∈ H \ Y :=
    mem_sdiff.mpr ⟨b h,fun l => off ⟨y,l,h⟩⟩
  have unique {M : Finset ℕ} (n : M.card = 2) {i j k : ℕ} (hi : i ∈ M)
      (hj : j ∈ M) (hk : k ∈ M) (ij : i ≠ j) (ik : i ≠ k) : j = k := by
    have eq := eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      (n.le.trans (card_pair ij).ge)
    exact (mem_singleton.mp ((mem_insert.mp (eq.ge hk)).resolve_left ik.symm)).symm
  obtain ⟨z,hz,n⟩ := mate x hx
  by_cases same : ∀ y ∈ B, c y = c z
  · refine ⟨A,a,hx,by omega,by intros;omega,?_⟩
    intro d k keep split
    by_contra bad
    obtain ⟨M,t,l,r⟩ := blocked d k bad
    have diff (v) (h : v ∈ A) : d z ≠ d v := by
      obtain ⟨w,p,q⟩ := mate v h
      have e : d w = d z := by rw [keep _ (fixed p),keep _ (fixed hz),same w p]
      rw [← e]
      exact (q d k bad).symm
    obtain ⟨v,h,w,p,ne⟩ := split
    exact ne (unique t (l _ hz) (r _ h) (r _ p) (diff v h) (diff w p))
  push Not at same
  obtain ⟨y,hy,ne⟩ := same
  have xy : x ≠ y := fun e => Finset.disjoint_left.mp sep hx (e.symm ▸ hy)
  refine ⟨{x,y},insert_subset (a hx) (singleton_subset_iff.mpr (b hy)),mem_insert_self ..,
    (card_pair xy).ge,fun s => ((mem_sdiff.mp (fixed hy)).2
      (s (mem_insert_of_mem (mem_singleton_self _)))).elim,?_⟩
  intro d k keep split
  by_contra bad
  obtain ⟨M,t,l,r⟩ := blocked d k bad
  have diff : d z ≠ d y := by rw [keep _ (fixed hz),keep _ (fixed hy)];exact ne.symm
  have eq := unique t (l _ hz) (r _ hx) (l _ hy) (n d k bad).symm diff
  obtain ⟨v,h,w,p,no⟩ := split
  simp only [mem_insert,mem_singleton] at h p
  apply no
  rcases h with rfl|rfl <;> rcases p with rfl|rfl <;> first | rfl | exact eq | exact eq.symm

end ThreeEdges.Slots
