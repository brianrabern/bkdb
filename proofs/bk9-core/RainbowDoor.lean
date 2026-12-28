import Fork
import JointWidth

/-! The first visit to a clique. A fixed port can send its color to
any movable port if we ignore the rows there. -/
namespace Reopen.Door
open Finset Function Joint
open scoped Classical

abbrev Board := Slot → Option C
def Legal (f : Board) (π : C → C) := Injective π ∧ ∀ s, f s ≠ some (π s.1)
def Mobile (f : Board) (j : C) :=
  ∃ π ρ, Legal f π ∧ Legal f ρ ∧ π j ≠ ρ j
def Loaded (f : Board) (a : C) (j : C) := ∀ b, f (j,b) = some a
def Wall (f : Board) := ∃ i a : C, ∀ j, j ≠ i → Loaded f a j
def Single (f : Board) (a : C) (j : C) (b : Bool) :=
  f (j,b) = some a ∧ ∀ e, f (j,e) = some a → e = b

noncomputable def choices (f : Board) (π : C → C) (k : C) :=
  univ.filter fun l => ∀ b, f (k,b) ≠ some (π l)

variable {f : Board} {π : C → C} {i j : C}

theorem wide (ok : Legal f π) (k : C) : 2 ≤ #(choices f π k) := by
  have le : #(univ \ choices f π k) ≤ 2 := by
    have sub : (univ \ choices f π k).image (some ∘ π) ⊆
        (univ : Finset Bool).image (fun b => f (k,b)) := by
      intro v hv
      obtain ⟨l,m,rfl⟩ := mem_image.mp hv
      have h := (mem_sdiff.mp m).2
      simp only [choices,mem_filter,mem_univ,true_and] at h
      push Not at h
      exact mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ (show Injective (some ∘ π) from fun _ _ h => ok.1 (Option.some.inj h))] at h
    simpa using h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  omega

theorem diag (ok : Legal f π) (k : C) : k ∈ choices f π k :=
  mem_filter.mpr ⟨mem_univ _,fun b => ok.2 (k,b)⟩

theorem twice (ok : Legal f π) (fixed : ¬Mobile f i) (j : C) (ne : j ≠ i)
    (a : choices f π i = {i,j}) (b : choices f π j = {i,j}) : False := by
  have works : Legal f (π ∘ Equiv.swap i j) := by
    refine ⟨ok.1.comp (Equiv.swap i j).injective,?_⟩
    rintro ⟨k,t⟩
    have m : Equiv.swap i j k ∈ choices f π k := by
      by_cases h : k = i
      · subst k; simp [a]
      by_cases d : k = j
      · subst k; simp [b]
      rw [Equiv.swap_apply_of_ne_of_ne h d]
      exact diag ok k
    exact (mem_filter.mp m).2 t
  exact fixed ⟨_,_,ok,works,by simpa [ok.1.eq_iff] using Ne.symm ne⟩

theorem transfer (ok : Legal f π) (fixed : ¬ Mobile f i) (move : Mobile f j) :
    ∃ ρ : C → C, Injective ρ ∧ ρ j = π i ∧ ∀ s : Slot, s.1 ≠ j → f s ≠ some (ρ s.1) := by
  let L := fun k => if k = j then {i} else choices f π k
  suffices hall : ∀ S : Finset C, #S ≤ #(S.biUnion L) by
    obtain ⟨σ,inj,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    refine ⟨π ∘ σ,ok.1.comp inj,congrArg π (show σ j = i by simpa [L] using m j),?_⟩
    rintro ⟨k,b⟩ (ne : k ≠ j)
    exact (mem_filter.mp (show σ k ∈ choices f π k by simpa [L,ne] using m k)).2 b
  intro S
  by_contra! lt
  let U := S.erase j
  have sub : U ⊆ S.biUnion L := by
    intro k m
    obtain ⟨ne,h⟩ := mem_erase.mp m
    exact mem_biUnion.mpr ⟨k,h,by simpa [L,ne] using diag ok k⟩
  have mj : j ∈ S := by
    by_contra h
    exact lt.not_ge (by simpa [U,erase_eq_of_notMem h] using card_le_card sub)
  have eq : U = S.biUnion L := eq_of_subset_of_card_le sub (by
    unfold U; rw [card_erase_of_mem mj]; omega)
  have mi : i ∈ U := eq.symm ▸ (mem_biUnion.mpr ⟨j,mj,by simp [L]⟩ : i ∈ S.biUnion L)
  have cl : ∀ k ∈ U, choices f π k ⊆ U := by
    intro k m l t
    obtain ⟨ne,h⟩ := mem_erase.mp m
    rw [eq]
    exact mem_biUnion.mpr ⟨k,h,by simpa [L,ne] using t⟩
  have two : 2 ≤ #U := (wide ok i).trans (card_le_card (cl i mi))
  have few : #U ≤ 2 := by
    obtain ⟨r,d,hr,hd,ne⟩ := move
    have get (ρ) (a : Legal f ρ) (h : 2 < #U) : ρ j = π j := by
      have sub' : U.image ρ ⊆ U.image π := by
        intro v mv
        obtain ⟨k,m,rfl⟩ := mem_image.mp mv
        obtain ⟨l,e⟩ := Finite.surjective_of_injective ok.1 (ρ k)
        exact mem_image.mpr ⟨l,cl k m (mem_filter.mpr ⟨mem_univ _,fun b => e.symm ▸ a.2 (k,b)⟩),e⟩
      have same := eq_of_subset_of_card_le sub' (by
        rw [card_image_of_injective _ ok.1,card_image_of_injective _ a.1])
      obtain ⟨l,e⟩ := Finite.surjective_of_injective ok.1 (ρ j)
      have out : l ∉ U := by
        intro ml
        obtain ⟨k,m,z⟩ := mem_image.mp (same.symm ▸ (mem_image.mpr ⟨l,ml,e⟩ : ρ j ∈ U.image π) :
          ρ j ∈ U.image ρ)
        exact notMem_erase j S (a.1 z ▸ m : j ∈ U)
      have eq' : insert j U = univ := eq_univ_of_card _ (by
        have nj : j ∉ U := notMem_erase j S
        rw [card_insert_of_notMem nj,Fintype.card_fin]
        have := card_le_univ (insert j U)
        rw [card_insert_of_notMem nj,Fintype.card_fin] at this
        omega)
      have lj := (mem_insert.mp (eq'.symm ▸ mem_univ l : l ∈ insert j U)).resolve_right out
      exact e.symm.trans (congrArg π lj)
    exact le_of_not_gt fun h => ne ((get r hr h).trans (get d hd h).symm)
  obtain ⟨k,m,n⟩ := exists_mem_notMem_of_card_lt_card (show #({i} : Finset C) < #U by simp; omega)
  have diff : k ≠ i := by simpa using n
  have pair : ({i,k} : Finset C) = U := eq_of_subset_of_card_le
    (insert_subset mi (singleton_subset_iff.mpr m)) (by simp [Ne.symm diff]; omega)
  have both (l) (h : l ∈ U) := (eq_of_subset_of_card_le (cl l h) (few.trans (wide ok l))).trans pair.symm
  exact twice ok fixed k diff (both i mi) (both k m)

def Twin (f : Board) (i : C) := ∃ j a, j ≠ i ∧ Loaded f a i ∧ Loaded f a j
noncomputable def openSlots (f : Board) := univ.filter fun s : Slot => ¬Twin f s.1
noncomputable def pay (f : Board) (a : C) :=
  univ.filter fun s : Slot => Mobile f s.1 ∧ Single f a s.1 s.2

/-- Each mobile port pays one distinct exit unless it has a double.
Two equal doubles block access to all four of their slots. -/
theorem exitCount (ok : Legal f π) (fixed : ¬ Mobile f i) :
    (#(openSlots f) ≤ 4 * #(pay f (π i)) + (if Wall f then 2 else 0)) ∧
    (¬Wall f → 1 ≤ #(pay f (π i))) ∧
    (∀ j, j ≠ i → ¬Mobile f j → 2 ≤ #(pay f (π i))) := by
  obtain ⟨W,size,cl,move⟩ := Fork.mobile (choices f π) (diag ok) (wide ok)
  have mobile (k) (m : k ∈ W) : Mobile f k := by
    obtain ⟨σ,inj,fit,ne⟩ := move k m
    exact ⟨_,π ∘ σ,ok,⟨ok.1.comp inj,fun s => (mem_filter.mp (fit s.1)).2 s.2⟩,
      fun e => ne (ok.1 e.symm)⟩
  have out : i ∉ W := fun m => fixed (mobile i m)
  have hit (k) (m : k ∈ W) (l) (n : l ∉ W) : ∃ b, f (k,b) = some (π l) := by
    by_contra! no
    exact n (cl k m (mem_filter.mpr ⟨mem_univ _,no⟩))
  let D := W.filter (Loaded f (π i))
  have count : #W ≤ #D + #(pay f (π i)) := by
    have sub : W \ D ⊆ (pay f (π i)).image Prod.fst := by
      intro k t
      obtain ⟨m,n⟩ := mem_sdiff.mp t
      obtain ⟨b,e⟩ := hit k m i out
      refine mem_image.mpr ⟨(k,b),mem_filter.mpr ⟨mem_univ _,mobile k m,e,?_⟩,rfl⟩
      intro u hu
      by_contra ne
      apply n
      refine mem_filter.mpr ⟨m,fun v => ?_⟩
      rcases (by decide : ∀ u b v : Bool, u ≠ b → v = u ∨ v = b) u b v ne with rfl|rfl
      · exact hu
      exact e
    have le := (card_le_card sub).trans card_image_le
    rw [card_sdiff_of_subset (filter_subset _ _)] at le
    unfold D; omega
  have full : #(openSlots f) ≤ 8 := by simpa [Slot,C] using card_le_univ (openSlots f)
  by_cases empty : #D = 0
  · exact ⟨by omega,fun _ => by omega,fun _ _ _ => by omega⟩
  obtain ⟨k,m⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  have all (j) (ne : j ≠ i) : j ∈ W := by
    by_contra n
    obtain ⟨b,h⟩ := hit k (mem_filter.mp m).1 j n
    exact ne (ok.1 (Option.some.inj (h.symm.trans ((mem_filter.mp m).2 b))))
  have eq : W = univ.erase i := by ext; simp only [mem_erase,mem_univ,and_true]; grind
  have three : #W = 3 := by rw [eq]; simp [C]
  refine ⟨?_,?_,fun j n fxd => (fxd (mobile j (all j n))).elim⟩
  rotate_left
  ·
    intro no
    by_contra! few
    have same := eq_of_subset_of_card_le (show D ⊆ W from filter_subset _ _) (by omega)
    exact no ⟨i,π i,fun j ne => (mem_filter.mp (same.symm ▸ all j ne : j ∈ D)).2⟩
  by_cases small : #D < 2
  · omega
  have dis : Disjoint (openSlots f) (D ×ˢ (univ : Finset Bool)) := by
    refine disjoint_left.mpr fun s ms md => ?_
    have h := (mem_product.mp md).1
    obtain ⟨j,mj,d⟩ := exists_mem_notMem_of_card_lt_card
      (show #({s.1} : Finset C) < #D by simp; omega)
    exact (mem_filter.mp ms).2 ⟨j,π i,by simpa using d,(mem_filter.mp h).2,(mem_filter.mp mj).2⟩
  have le := card_le_univ (openSlots f ∪ D ×ˢ (univ : Finset Bool))
  rw [card_union_of_disjoint dis,card_product,card_univ,Fintype.card_bool] at le
  change #(openSlots f) + #D * 2 ≤ 8 at le
  by_cases none : #(pay f (π i)) = 0
  · have same := eq_of_subset_of_card_le (show D ⊆ W from filter_subset _ _) (by omega)
    have wall : Wall f := ⟨i,π i,fun j ne => (mem_filter.mp (same.symm ▸ all j ne : j ∈ D)).2⟩
    rw [ite_eq_left wall]
    omega
  omega

theorem toll (ok : Legal f π) (fixed : ¬ Mobile f i) :
    #(openSlots f) ≤ 4 * #(pay f (π i)) + (if Wall f then 2 else 0) :=
  (exitCount ok fixed).1

end Reopen.Door
