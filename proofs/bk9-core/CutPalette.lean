import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Hall obstructions across a cut. The two shores may be colored independently.
See docs/CUT_PALETTES.md for the graph applications and the Ore example. -/

namespace CutPalette
open Finset Function
open scoped Classical
variable {I C : Type} [Fintype I] [Fintype C]

def Blocked (a b : I → C) : Prop :=
  ∀ f : C → C, Injective f → ∃ i, f (a i) = b i

def Star (a b : I → C) : Prop :=
  ∃ c, ∀ d, ∃ i, a i = c ∧ b i = d

theorem rectangle {a b : I → C} (h : Blocked a b) :
    ∃ S T : Finset C, Fintype.card C < S.card + T.card ∧
      (∀ x ∈ S, ∀ y ∈ T, ∃ i, a i = x ∧ b i = y) ∧
      S.card * T.card ≤ Fintype.card I := by
  let t := fun x => univ.filter fun y => ∀ i, a i = x → b i ≠ y
  have bad : ¬ ∀ S : Finset C, S.card ≤ (S.biUnion t).card := by
    intro good
    obtain ⟨f,hf,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp good
    obtain ⟨i,hi⟩ := h f hf
    exact (mem_filter.mp (m (a i))).2 i rfl hi.symm
  push Not at bad
  obtain ⟨S,hS⟩ := bad
  let T := (S.biUnion t)ᶜ
  have full : ∀ x ∈ S, ∀ y ∈ T, ∃ i, a i = x ∧ b i = y := by
    intro x hx y hy
    by_contra! hn
    exact mem_compl.mp hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  refine ⟨S,T,?_,full,?_⟩
  · have ht := card_le_univ (S.biUnion t)
    dsimp [T]
    rw [card_compl]
    omega
  · have sub : S ×ˢ T ⊆ univ.image (fun i => (a i,b i)) := by
      rintro ⟨x,y⟩ hm
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      obtain ⟨i,hx',hy'⟩ := full x hx y hy
      exact mem_image.mpr ⟨i,mem_univ _,Prod.ext hx' hy'⟩
    rw [← card_product]
    exact (card_le_card sub).trans (card_image_le.trans (le_of_eq card_univ))

theorem star_or {a b : I → C} (small : Fintype.card I + 2 < 2 * Fintype.card C)
    (h : Blocked a b) : Star a b ∨ Star b a := by
  obtain ⟨S,T,hs,H,hm⟩ := rectangle h
  have ls := card_le_univ S
  have lt := card_le_univ T
  by_cases e : S.card = 1
  · have t := eq_univ_of_card T (by omega)
    obtain ⟨x,rfl⟩ := card_eq_one.mp e
    exact Or.inl ⟨x,fun y => H x (mem_singleton_self _) y (t ▸ mem_univ _)⟩
  by_cases d : T.card = 1
  · have s := eq_univ_of_card S (by omega)
    obtain ⟨y,rfl⟩ := card_eq_one.mp d
    right
    refine ⟨y,fun x => ?_⟩
    obtain ⟨i,u,v⟩ := H x (s ▸ mem_univ _) y (mem_singleton_self _)
    exact ⟨i,v,u⟩
  have u : 2 ≤ S.card := by omega
  have v : 2 ≤ T.card := by omega
  exfalso
  nlinarith

variable {a b : I → C}

theorem sizes {c : C} (h : ∀ d, ∃ i, a i = c ∧ b i = d) :
    Fintype.card C + (univ.filter fun i => a i ≠ c).card ≤ Fintype.card I := by
  have l : (univ : Finset C).card ≤ (univ.filter fun i => a i = c).card := by
    apply card_le_card_of_surjOn b
    intro d _
    obtain ⟨i,u,v⟩ := h d
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩,v⟩
  rw [card_univ] at l
  have r := card_filter_add_card_filter_not (s := univ) (fun i => a i = c)
  rw [card_univ] at r
  exact (Nat.add_le_add_right l _).trans (le_of_eq r)

omit [Fintype I] [Fintype C] in
theorem Star.onto (h : Star a b) : Surjective b := by
  obtain ⟨_,h⟩ := h
  exact fun d => (h d).imp fun _ p => p.2

theorem Star.misses (h : Star a b) (small : Fintype.card I + 2 < 2 * Fintype.card C) :
    ¬ Surjective a := by
  obtain ⟨c,h⟩ := h
  intro ha
  have l : (univ.erase c).card ≤ (univ.filter fun i => a i ≠ c).card := by
    apply card_le_card_of_surjOn a
    intro d hd
    obtain ⟨i,hi⟩ := ha d
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ (mem_erase.mp hd).1⟩,hi⟩
  rw [card_erase_of_mem (mem_univ _),card_univ] at l
  have r := sizes h
  omega

theorem uniform {A B : Set (I → C)} (ha : A.Nonempty) (hb : B.Nonempty)
    (small : Fintype.card I + 2 < 2 * Fintype.card C)
    (h : ∀ a ∈ A, ∀ b ∈ B, Blocked a b) :
    (∀ a ∈ A, ∀ b ∈ B, Star a b) ∨ (∀ b ∈ B, ∀ a ∈ A, Star b a) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rcases star_or small (h x hx y hy) with p|p
  · left
    intro a ma b mb
    have q := (star_or small (h a ma y hy)).resolve_right fun r => r.misses small p.onto
    exact (star_or small (h a ma b mb)).resolve_right fun r => q.misses small r.onto
  · right
    intro b mb a ma
    have q := (star_or small (h x hx b mb)).resolve_left fun r => r.misses small p.onto
    exact (star_or small (h a ma b mb)).resolve_left fun r => q.misses small r.onto

def Drop (b : I → C) (i : I) : Prop := ∀ d, ∃ k, k ≠ i ∧ b k = d

/-- For each boundary edge, some pair of colorings agrees only there.
    Restrict a coloring of the graph with that edge removed. -/
def Essential (A B : Set (I → C)) : Prop :=
  ∀ i, ∃ a ∈ A, ∃ b ∈ B, ∀ k, k ≠ i → a k ≠ b k

theorem Drop.rigid {i : I} (h : Drop b i) (n : Fintype.card I = Fintype.card C + 1)
    {j k : I} (hj : j ≠ i) (hk : k ≠ i) (e : b j = b k) : j = k := by
  have u : (univ.erase i).image b = univ := by
    apply eq_univ_iff_forall.mpr
    intro d
    obtain ⟨w,hw,v⟩ := h d
    exact mem_image.mpr ⟨w,mem_erase.mpr ⟨hw,mem_univ _⟩,v⟩
  have inj : Set.InjOn b (↑(univ.erase i) : Set I) := by
    apply card_image_iff.mp
    rw [u,card_erase_of_mem (mem_univ _),card_univ,card_univ,n]
    omega
  exact inj (mem_erase.mpr ⟨hj,mem_univ _⟩) (mem_erase.mpr ⟨hk,mem_univ _⟩) e

theorem partners (n : Fintype.card I = Fintype.card C + 1)
    {i j : I} (h : Drop b i) (g : Drop b j) (ne : i ≠ j) : b i = b j := by
  obtain ⟨k,hk,e⟩ := h (b i)
  by_cases x : k = j
  · exact e.symm.trans (congrArg b x)
  exact False.elim (hk (g.rigid n x ne e))

omit [Fintype I] [Fintype C] in
theorem Essential.moves {A B : Set (I → C)} (crit : Essential A B)
    {i : I} (hi : ∀ b ∈ B, Drop b i) :
    ∃ a ∈ A, ∀ c, ∃ k, k ≠ i ∧ a k ≠ c := by
  obtain ⟨a,ma,b,mb,good⟩ := crit i
  refine ⟨a,ma,fun c => ?_⟩
  obtain ⟨k,hk,e⟩ := hi b mb c
  exact ⟨k,hk,e ▸ good k hk⟩

/-- Either the first shore is always monochromatic, or the same two
    positions are the only possible exceptions. Each actually moves. -/
def Shape (A B : Set (I → C)) : Prop :=
  (∀ a ∈ A, ∃ c, ∀ k, a k = c) ∨
  ∃ i j : I, i ≠ j ∧
    (∀ b ∈ B, Drop b i ∧ Drop b j ∧ b i = b j) ∧
    (∀ a ∈ A, ∃ c, (∀ k, k ≠ i → k ≠ j → a k = c) ∧ (a i = c ∨ a j = c)) ∧
    (∃ a ∈ A, ∃ c, a i ≠ c ∧ ∀ k, k ≠ i → a k = c) ∧
    (∃ a ∈ A, ∃ c, a j ≠ c ∧ ∀ k, k ≠ j → a k = c)

theorem center {A B : Set (I → C)}
    (n : Fintype.card I = Fintype.card C + 1) (q : 4 ≤ Fintype.card C)
    (hb : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, Star a b) {a} (ma : a ∈ A) :
    ∃ c, (∀ i, a i ≠ c → ∀ k, k ≠ i → a k = c) ∧
      (∀ i, a i ≠ c → ∀ b ∈ B, Drop b i) := by
  obtain ⟨y,hy⟩ := hb
  obtain ⟨c,hc⟩ := h a ma y hy
  have one : ∀ i, a i ≠ c → ∀ k, k ≠ i → a k = c := by
    intro i hi k hk
    by_contra g
    have d : ({k,i} : Finset I) ⊆ univ.filter fun x => a x ≠ c := by
      simpa [insert_subset_iff] using And.intro g hi
    have l := card_le_card d
    rw [card_pair hk] at l
    have u := sizes hc
    omega
  refine ⟨c,one,?_⟩
  intro i hi b mb d
  obtain ⟨z,hz⟩ := h a ma b mb
  have eq : z = c := by
    by_contra e
    have sub : univ.erase i ⊆ univ.filter fun x => a x ≠ z := by
      intro k mk
      exact mem_filter.mpr ⟨mem_univ _,fun eq => e (eq.symm.trans (one i hi k (mem_erase.mp mk).1))⟩
    have l := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ] at l
    have u := sizes hz
    omega
  obtain ⟨k,hk,hk'⟩ := hz d
  exact ⟨k,fun e => hi (e ▸ hk.trans eq),hk'⟩

theorem shape {A B : Set (I → C)}
    (n : Fintype.card I = Fintype.card C + 1) (q : 4 ≤ Fintype.card C)
    (hb : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, Star a b)
    (crit : Essential A B) : Shape A B := by
  unfold Shape
  by_cases mono : ∀ a ∈ A, ∃ c, ∀ k, a k = c
  · exact Or.inl mono
  right
  push Not at mono
  obtain ⟨x,mx,ex⟩ := mono
  obtain ⟨c,r,s⟩ := center n q hb h mx
  obtain ⟨i,hi⟩ := ex c
  obtain ⟨y,my,ey⟩ := crit.moves (s i hi)
  obtain ⟨d,t,u⟩ := center n q hb h my
  obtain ⟨j,ne,hj⟩ := ey d
  refine ⟨i,j,Ne.symm ne,fun b mb =>
    ⟨s i hi b mb,u j hj b mb,partners n (s i hi b mb) (u j hj b mb) (Ne.symm ne)⟩,
    ?_,⟨x,mx,c,hi,r i hi⟩,⟨y,my,d,hj,t j hj⟩⟩
  intro a ma
  obtain ⟨z,v,w⟩ := center n q hb h ma
  refine ⟨z,?_,or_iff_not_imp_left.mpr fun e => v i e j ne⟩
  intro k ki kj
  by_contra e
  obtain ⟨b,mb⟩ := hb
  have p := partners n (s i hi b mb) (w k e b mb) (Ne.symm ki)
  have f := partners n (s i hi b mb) (u j hj b mb) (Ne.symm ne)
  exact kj ((s i hi b mb).rigid n ki ne (p.symm.trans f))

def Oriented (A B : Set (I → C)) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, Star a b) ∧ Shape A B

theorem oneExtra {A B : Set (I → C)} (ha : A.Nonempty) (hb : B.Nonempty)
    (n : Fintype.card I = Fintype.card C + 1) (q : 4 ≤ Fintype.card C)
    (h : ∀ a ∈ A, ∀ b ∈ B, Blocked a b) (crit : Essential A B) :
    Oriented A B ∨ Oriented B A := by
  rcases uniform ha hb (by omega) h with r|r
  · exact Or.inl ⟨r,shape n q hb r crit⟩
  · right
    refine ⟨r,?_⟩
    apply shape n q ha r
    intro i
    obtain ⟨a,ma,b,mb,k⟩ := crit i
    exact ⟨b,mb,a,ma,fun j hj => Ne.symm (k j hj)⟩

section Graph
variable {V : Type} (G : SimpleGraph V) (X : Set V)

abbrev Boundary := {e : V × V // e.1 ∈ X ∧ e.2 ∉ X ∧ G.Adj e.1 e.2}

variable (C : Type)

def Traces (Y : Set V) (p : Boundary G X → V) : Set (Boundary G X → C) :=
  {a | ∃ f : V → C, (∀ x ∈ Y, ∀ y ∈ Y, G.Adj x y → f x ≠ f y) ∧ a = f ∘ p}

abbrev Left := Traces G X C X (fun i => i.val.1)
abbrev Right := Traces G X C Xᶜ (fun i => i.val.2)

def Uncolorable : Prop := ∀ f : V → C, ∃ x y, G.Adj x y ∧ f x = f y

def EdgeMinimal : Prop :=
  ∀ x y, G.Adj x y → ∃ f : V → C, ∀ u v, G.Adj u v → f u = f v →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x)

theorem incompatible (h : Uncolorable G C) :
    ∀ a ∈ Left G X C, ∀ b ∈ Right G X C, Blocked a b := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ p hp
  obtain ⟨x,y,e,d⟩ := h (fun v => if v ∈ X then p (f v) else g v)
  by_cases u : x ∈ X <;> by_cases v : y ∈ X <;> simp only [u,v,ite_true,ite_false] at d
  · exact (hf x u y v e (hp d)).elim
  · exact ⟨⟨(x,y),u,v,e⟩,d⟩
  · exact ⟨⟨(y,x),v,u,e.symm⟩,d.symm⟩
  · exact (hg x u y v e d).elim

theorem necessary (m : EdgeMinimal G C) :
    Essential (Left G X C) (Right G X C) := by
  rintro ⟨⟨x,y⟩,hx,hy,e⟩
  obtain ⟨f,hf⟩ := m x y e
  refine ⟨_,⟨f,?_,rfl⟩,_,⟨f,?_,rfl⟩,?_⟩
  · intro u hu v hv a d
    rcases hf u v a d with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact hy hv
    · exact hy hu
  · intro u hu v hv a d
    rcases hf u v a d with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact hu hx
    · exact hv hx
  · rintro ⟨⟨u,v⟩,hu,hv,a⟩ ne d
    rcases hf u v a d with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · exact ne rfl
    · exact hy hu

variable [Fintype V] [Fintype C]

theorem cut_oneExtra (h : Uncolorable G C) (m : EdgeMinimal G C)
    (q : 4 ≤ Fintype.card C)
    (n : Fintype.card (Boundary G X) = Fintype.card C + 1) :
    Oriented (Left G X C) (Right G X C) ∨ Oriented (Right G X C) (Left G X C) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Boundary G X) by omega)
  obtain ⟨a,ma,b,mb,_⟩ := necessary G X C m i
  exact oneExtra ⟨a,ma⟩ ⟨b,mb⟩ n q (incompatible G X C h) (necessary G X C m)

end Graph
private theorem light (b : I → C) (P : Finset I) (l : ℕ)
    (h : Fintype.card I < P.card + (Fintype.card C - P.card) * (l+1)) :
    ∃ d, d ∉ P.image b ∧ (univ.filter fun i => b i = d).card ≤ l := by
  by_contra! bad
  let T := (P.image b)ᶜ
  have bound : (Fintype.card C - P.card) * (l+1) ≤ (Pᶜ).card := by
    calc
      _ ≤ T.card * (l+1) := by
        apply Nat.mul_le_mul_right
        dsimp [T]
        rw [card_compl]
        have im : (P.image b).card ≤ P.card := card_image_le
        omega
      _ = ∑ _d ∈ T, (l+1) := by simp
      _ ≤ ∑ d ∈ T, (univ.filter fun i => b i = d).card :=
        sum_le_sum fun d md => bad d (mem_compl.mp md)
      _ = _ := sum_card_fiberwise_eq_card_filter univ T b
      _ ≤ _ := card_le_card (by
        intro i mi
        exact mem_compl.mpr fun e => mem_compl.mp (mem_filter.mp mi).2 (mem_image_of_mem b e))
  rw [card_compl] at bound
  have := card_le_univ P
  omega

/-- One vertex can hit a whole color class using at most two new edges,
    paid for by the incidences lost there. Every trace has a conflict. -/
theorem twoEdges {V : Type} (p : I → V) (b : I → C) (onto : Surjective b)
    (small : Fintype.card I + 2 ≤ 2 * Fintype.card C)
    (balanced : ∀ i, 2 * (univ.filter fun k => p k = p i).card ≤ Fintype.card C + 1) :
    ∃ (i : I) (K : Finset I), K.card ≤ 2 ∧ K.card ≤ (univ.filter fun k => p k = p i).card ∧
      (∀ k ∈ K, p k ≠ p i) ∧
      ∀ a : V → C, Star (a ∘ p) b → ∃ k ∈ K, a (p i) = a (p k) := by
  obtain ⟨d,_,hd⟩ := light b ∅ 1 (by simp; omega)
  obtain ⟨i,hi⟩ := onto d
  have eq : (univ.filter fun k => b k = d) = {i} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · simpa using hd
  let P := univ.filter fun k => p k = p i
  have pos : 0 < P.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have cost : Fintype.card I < P.card + (Fintype.card C - P.card) * (min 2 P.card + 1) := by
    have bal : 2 * P.card ≤ Fintype.card C + 1 := balanced i
    by_cases e : P.card = 1
    · rw [e,show min 2 1 = 1 from rfl]
      omega
    rw [min_eq_left (by omega : 2 ≤ P.card)]
    omega
  obtain ⟨e,he,le⟩ := light b P _ cost
  refine ⟨i,_,le.trans (min_le_left ..),le.trans (min_le_right ..),?_,?_⟩
  · intro k mk same
    exact he (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,same⟩,(mem_filter.mp mk).2⟩)
  · rintro a ⟨c,hc⟩
    obtain ⟨j,hj,ej⟩ := hc d
    have ji : j = i := mem_singleton.mp (eq ▸ (show j ∈ univ.filter fun k => b k = d from
      mem_filter.mpr ⟨mem_univ _,ej⟩))
    obtain ⟨k,hk,ek⟩ := hc e
    subst j
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,ek⟩,hj.trans hk.symm⟩

end CutPalette
#print axioms CutPalette.uniform
#print axioms CutPalette.cut_oneExtra
#print axioms CutPalette.twoEdges
