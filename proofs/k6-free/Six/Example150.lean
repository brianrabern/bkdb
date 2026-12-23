import Six.Packing

/-! # The simultaneous cycle packings alone are consistent

The Cartesian product of C₅ and the circulant on 30 vertices with
steps ±1 and ±3. No exchange traces are asserted here. -/
open Finset Relation BK9.GallaiForest
namespace BK9.Six.Example150

abbrev V := Fin 30 × Fin 5

def base (i j : Fin 30) : Prop := j = i+1 ∨ j = i-1 ∨ j = i+3 ∨ j = i-3
def ring (a b : Fin 5) : Prop := b = a+1 ∨ b = a-1
instance : DecidableRel base := fun _ _ => by unfold base; infer_instance
instance : DecidableRel ring := fun _ _ => by unfold ring; infer_instance

def edge (u v : V) : Prop :=
  (base u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ ring u.2 v.2)
instance : DecidableRel edge := fun _ _ => by unfold edge; infer_instance

def graph : SimpleGraph V where
  Adj := edge
  symm := by
    have s : ∀ i j, base i j → base j i := by decide +kernel
    have t : ∀ i j, ring i j → ring j i := by decide +kernel
    exact ⟨fun _ _ h => h.imp (fun a => ⟨s _ _ a.1,a.2.symm⟩) (fun a => ⟨a.1.symm,t _ _ a.2⟩)⟩
  loopless := by
    have s : ∀ i, ¬ base i i := by decide +kernel
    have t : ∀ i, ¬ ring i i := by decide +kernel
    exact ⟨fun _ h => h.elim (fun a => s _ a.1) (fun a => t _ a.2)⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem free : graph.CliqueFree 3 := by
  have parity : ∀ i j, base i j → i.val % 2 ≠ j.val % 2 := by decide +kernel
  have no : ∀ i j k, ring i j → ring i k → ¬ ring j k := by decide +kernel
  have ir : ∀ i, ¬ ring i i := by decide +kernel
  have triple : ∀ a b c : V, edge a b → edge a c → ¬ edge b c := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    simp only [edge]
    rintro (⟨a,h⟩|⟨h,a⟩) (⟨b,l⟩|⟨l,b⟩) (⟨c,t⟩|⟨t,c⟩) <;> subst_vars
    all_goals first | exact ir _ a | exact ir _ b | exact ir _ c | exact no _ _ _ a b c |
      (have := parity _ _ a; have := parity _ _ b; have := parity _ _ c; omega) |
      (have := parity _ _ a; contradiction) | (have := parity _ _ b; contradiction) |
      (have := parity _ _ c; contradiction)
  intro s hs
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp hs.2
  exact triple i j k (hs.1 (by simp) (by simp) ij) (hs.1 (by simp) (by simp) ik)
    (hs.1 (by simp) (by simp) jk)

theorem regular (v : V) : graph.degree v = 6 := by
  rcases v with ⟨i,a⟩
  have eq : anchors graph univ (i,a) =
      {(i+1,a),(i-1,a),(i+3,a),(i-3,a),(i,a+1),(i,a-1)} := by
    ext ⟨j,b⟩
    simp only [mem_anchors,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
    change edge (i,a) (j,b) ↔ _
    simp only [edge,base,ring]
    grind only
  rw [← degIn_univ,degIn,eq]
  revert i a
  decide +kernel

def line (i : Fin 30) : Finset V := {(i,0),(i,1),(i,2),(i,3),(i,4)}

theorem on_line {i j : Fin 30} {a : Fin 5} : (j,a) ∈ line i ↔ j = i := by
  simp only [line,mem_insert,mem_singleton,Prod.mk.injEq]
  fin_cases a <;> simp

theorem cycle (i : Fin 30) : SixCycle graph (line i) := by
  have size : (line i).card = 5 := by simp [line]
  refine ⟨⟨by rw [size]; decide,by omega,?_,?_⟩,size.ge,fun _ _ => regular _⟩
  · have all : ∀ v ∈ line i, Reach graph (line i) (i,0) v := by
      rintro ⟨j,a⟩ h
      obtain rfl := on_line.mp h
      have step : ∀ a b, ring a b → Reach graph (line j) (j,0) (j,a) →
          Reach graph (line j) (j,0) (j,b) :=
        fun _ _ e h => h.tail ⟨Or.inr ⟨rfl,e⟩,on_line.mpr rfl⟩
      have one := step 0 1 (by decide) .refl
      have two := step 1 2 (by decide) one
      have three := step 2 3 (by decide) two
      have four := step 3 4 (by decide) three
      fin_cases a <;> first | exact ReflTransGen.refl | assumption
    intro u hu v hv
    exact (Reach.symm (all u hu) (on_line.mpr rfl)).trans (all v hv)
  rintro ⟨j,a⟩ h
  have eq : j = i := on_line.mp h
  subst j
  clear h
  revert i a
  decide +kernel

theorem separate {i j : Fin 30} (ne : i ≠ j) (miss : ¬ base i j) :
    Apart graph (line i) (line j) := by
  constructor
  · apply disjoint_left.mpr
    rintro ⟨k,a⟩ h l
    exact ne ((on_line.mp h).symm.trans (on_line.mp l))
  rintro ⟨k,a⟩ h ⟨l,b⟩ m e
  have t := on_line.mp h
  have u := on_line.mp m
  subst k l
  exact (show edge (i,a) (j,b) from e).elim (fun g => miss g.1) (fun g => ne g.1)

theorem centre (a : Fin 5) : Centre graph (0,a) := by
  refine ⟨regular _,fun _ _ => regular _,line 1,line 3,line 29,cycle _,cycle _,cycle _,
    separate (by decide) (by decide),separate (by decide) (by decide),
    separate (by decide) (by decide),by simp [on_line],?_⟩
  exact ⟨⟨(1,a),on_line.mpr rfl,Or.inl ⟨by dsimp only; decide,rfl⟩⟩,
    ⟨(3,a),on_line.mpr rfl,Or.inl ⟨by dsimp only; decide,rfl⟩⟩,
    ⟨(29,a),on_line.mpr rfl,Or.inl ⟨by dsimp only; decide,rfl⟩⟩⟩

theorem pack (a : Fin 5) : PackedAt graph (line 0) (0,a) := by
  have away (j : Fin 30) (ne : (0 : Fin 30) ≠ j) (m : ¬ base 0 j) :
      Apart graph ((line 0).erase (0,a)) (line j) :=
    ⟨(separate ne m).1.mono_left (erase_subset ..),
      fun _ h => (separate ne m).2 _ (mem_erase.mp h).2⟩
  exact ⟨line 1,line 3,line 5,line 7,cycle _,cycle _,cycle _,cycle _,
    separate (by decide) (by decide),separate (by decide) (by decide),
    separate (by decide) (by decide),separate (by decide) (by decide),
    separate (by decide) (by decide),separate (by decide) (by decide),
    disjoint_left.mpr (by rintro ⟨i,b⟩ h k; simp [on_line] at h k; grind),
    disjoint_left.mpr (by rintro ⟨i,b⟩ h k; simp [on_line] at h k; grind),
    ⟨(1,a),on_line.mpr rfl,Or.inl ⟨by dsimp only; decide,rfl⟩⟩,
    ⟨(3,a),on_line.mpr rfl,Or.inl ⟨by dsimp only; decide,rfl⟩⟩,
    (separate (by decide) (by decide)).1,(separate (by decide) (by decide)).1,
    away 5 (by decide) (by decide),away 7 (by decide) (by decide)⟩

theorem colour : graph.Colorable 3 := by
  let f : Fin 30 → Fin 5 → ℕ := fun i a => (i.val % 2 + if a = 4 then 2 else a.val % 2) % 3
  have h : ∀ i j a, base i j → f i a ≠ f j a := by unfold f; decide +kernel
  have t : ∀ i a b, ring a b → f i a ≠ f i b := by unfold f; decide +kernel
  rw [← colOn_univ_iff]
  refine ⟨fun v => f v.1 v.2,fun _ _ => Nat.mod_lt _ (by decide),?_⟩
  rintro ⟨i,a⟩ _ ⟨j,b⟩ _ e
  have g : edge (i,a) (j,b) := e
  simp only [edge] at g
  rcases g with ⟨l,rfl⟩|⟨rfl,l⟩
  · exact h _ _ _ l
  exact t _ _ _ l

theorem witness : Fintype.card V = 150 ∧ graph.CliqueFree 3 ∧ (∀ v, graph.degree v = 6) ∧
    graph.Colorable 3 ∧ AdjacentPackings graph :=
  ⟨by decide +kernel,free,regular,colour,line 0,cycle 0,(0,0),on_line.mpr rfl,
    (0,1),on_line.mpr rfl,Or.inr ⟨rfl,by decide⟩,centre 0,centre 1,pack 0,pack 1⟩

end BK9.Six.Example150
