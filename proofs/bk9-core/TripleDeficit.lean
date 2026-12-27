import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-! Tight subsets in the two-slot test for the fourth color.
All deficiencies are expressed without truncated subtraction. -/

namespace TripleDeficit
open Finset
variable {R S : Type*} [DecidableEq R] [DecidableEq S]

def Top (N : R → Finset S) (A : Finset R) (d : ℕ) :=
  A.card = (A.biUnion N).card + d + 1 ∧
  ∀ Y : Finset R, Y ⊂ A → Y.card ≤ (Y.biUnion N).card + d

def Tight (N : R → Finset S) (A : Finset R) (d : ℕ) (Y : Finset R) :=
  Y ⊂ A ∧ Y.card = (Y.biUnion N).card + d

variable {N : R → Finset S} {A Y Z : Finset R} {d : ℕ}

omit [DecidableEq R] [DecidableEq S] in
theorem proper_of_miss {x : R} (sub : Y ⊆ A) (m : x ∈ A) (n : x ∉ Y) : Y ⊂ A :=
  ⟨sub,fun h => n (h m)⟩

theorem count (N : R → Finset S) (Y Z : Finset R) :
    ((Y ∪ Z).biUnion N).card + ((Y ∩ Z).biUnion N).card ≤
        (Y.biUnion N).card + (Z.biUnion N).card := by
  rw [union_biUnion, ← card_union_add_card_inter (Y.biUnion N) (Z.biUnion N)]
  apply Nat.add_le_add_left
  apply card_le_card
  intro s ms
  obtain ⟨r,mr,h⟩ := mem_biUnion.mp ms
  obtain ⟨my,mz⟩ := mem_inter.mp mr
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,my,h⟩,mem_biUnion.mpr ⟨r,mz,h⟩⟩

theorem join (top : Top N A d) (a : Tight N A d Y) (b : Tight N A d Z)
    (small : Y ∪ Z ⊂ A) : Tight N A d (Y ∪ Z) := by
  have s := count N Y Z
  have t := card_union_add_card_inter Y Z
  have u := top.2 _ small
  have i := top.2 (Y ∩ Z) (Finset.ssubset_of_subset_of_ssubset inter_subset_left a.1)
  refine ⟨small,?_⟩
  have := a.2
  have := b.2
  omega

/-- If after deleting the two rows and spending one slot we can still
attain the old maximum, a tight subset avoids both rows but uses the slot. -/
theorem witness {x y : R} {s : S} (top : Top N A d)
    (maximal : ∀ U : Finset R, U.card ≤ (U.biUnion N).card + d + 1)
    (xa : x ∈ A) (sx : s ∈ N x)
    (xy : x ∉ Z) (yy : y ∉ Z)
    (stay : ((Z.biUnion N).erase s).card + d + 1 ≤ Z.card) :
    Tight N A d (A ∩ Z) ∧ s ∈ (A ∩ Z).biUnion N ∧ x ∉ A ∩ Z ∧ y ∉ A ∩ Z := by
  have p : A ∩ Z ⊂ A := proper_of_miss inter_subset_left xa
    (fun h => xy (mem_inter.mp h).2)
  have a := top.1
  have b := top.2 _ p
  have c := maximal (A ∪ Z)
  have h := count N A Z
  have u := card_union_add_card_inter A Z
  have es : s ∈ Z.biUnion N := by
    by_contra no
    rw [erase_eq_of_notMem no] at stay
    omega
  have l := card_erase_lt_of_mem es
  rw [card_erase_of_mem es] at stay
  refine ⟨⟨p,by omega⟩,?_,fun m => xy (mem_inter.mp m).2,fun m => yy (mem_inter.mp m).2⟩
  have eq : (A ∩ Z).biUnion N = (A.biUnion N) ∩ (Z.biUnion N) := by
    apply eq_of_subset_of_card_le
    · intro i mi
      obtain ⟨r,mr,ir⟩ := mem_biUnion.mp mi
      obtain ⟨ma,mz⟩ := mem_inter.mp mr
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨r,ma,ir⟩,mem_biUnion.mpr ⟨r,mz,ir⟩⟩
    have f := card_union_add_card_inter (A.biUnion N) (Z.biUnion N)
    rw [union_biUnion] at h c
    omega
  rw [eq]
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,xa,sx⟩,es⟩


/-- A slot on a repeated port has a tight witness missing the pair.
Here s can also be the ordinary slot accompanying a mark slot. -/
def Witnessed (N : R → Finset S) (A : Finset R) (d : ℕ) (x : R) (s : S) :=
  ∃ y ∈ A, y ≠ x ∧ s ∈ N y ∧
    ∃ Z, Tight N A d Z ∧ x ∉ Z ∧ y ∉ Z ∧ s ∈ Z.biUnion N

/-- At least one incidence of each row lacks such a witness. -/
theorem exposed {x : R} (top : Top N A d) (mx : x ∈ A)
    (h : ∃ t ∈ N x, Witnessed N A d x t) :
    ∃ s ∈ N x, ¬ Witnessed N A d x s ∧
      ∃ Y, Tight N A d Y ∧ x ∉ Y ∧ s ∉ Y.biUnion N ∧
        ∀ t ∈ N x, Witnessed N A d x t → t ∈ Y.biUnion N := by
  classical
  · obtain ⟨_,_,y,my,n,_,Z,tz,nx,ny,_⟩ := h
    let F := A.powerset.filter fun W =>
      Tight N A d W ∧ x ∉ W ∧ ∃ u ∈ A, u ≠ x ∧ u ∉ W
    obtain ⟨W,mw,maxw⟩ := exists_max_image F card
      ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr tz.1.1,tz,nx,y,my,n,ny⟩⟩
    obtain ⟨_,tw,wx,z,mz,zn,zw⟩ := mem_filter.mp mw
    have hit : ∀ t ∈ N x, Witnessed N A d x t → t ∈ W.biUnion N := by
      rintro t _ ⟨i,mi,ni,ti,U,tu,xu,iu,ut⟩
      by_contra no
      have iw : i ∉ W := fun m => no (mem_biUnion.mpr ⟨_,m,ti⟩)
      have p := proper_of_miss (union_subset tw.1.1 tu.1.1) mx
        (show x ∉ W ∪ U by simp [wx,xu])
      have m : W ∪ U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr p.1,
        join top tw tu p,by simp [wx,xu],i,mi,ni,by simp [iw,iu]⟩
      have eq := eq_of_subset_of_card_le subset_union_left (maxw _ m)
      exact no (mem_biUnion.mpr (by
        obtain ⟨j,mj,tj⟩ := mem_biUnion.mp ut
        exact ⟨j,by rw [eq]; exact mem_union_right _ mj,tj⟩))
    have miss : ¬ N x ⊆ W.biUnion N := by
      intro sub
      have p := proper_of_miss (insert_subset_iff.mpr ⟨mx,tw.1.1⟩) mz
        (show z ∉ insert x W by simp [zn,zw])
      have b := top.2 _ p
      rw [card_insert_of_notMem wx,biUnion_insert,union_eq_right.mpr sub] at b
      have := tw.2
      omega
    obtain ⟨s,ms,no⟩ := not_subset.mp miss
    exact ⟨s,ms,fun w => no (hit s ms w),W,tw,wx,no,hit⟩

def Pure (N : R → Finset S) (A : Finset R) (d : ℕ) (x : R) (s : S) :=
  s ∈ N x ∧ (∃ t ∈ N x, Witnessed N A d x t) ∧
    ∀ t ∈ N x, t ≠ s → Witnessed N A d x t

theorem pure_set {x : R} {s : S} (top : Top N A d) (m : x ∈ A)
    (p : Pure N A d x s) :
    ∃ Y, Tight N A d Y ∧ s ∉ Y.biUnion N ∧ N x ⊆ insert s (Y.biUnion N) := by
  obtain ⟨t,mt,no,Y,ty,_,miss,hit⟩ := exposed top m p.2.1
  have e : t = s := Classical.byContradiction fun n => no (p.2.2 t mt n)
  subst t
  refine ⟨Y,ty,miss,fun t ht => mem_insert.mpr ?_⟩
  by_cases h : t = s
  · exact .inl h
  exact .inr (hit _ ht (p.2.2 _ ht h))

/-- A slot meeting three rows cannot be the sole unwitnessed slot of
two of them. -/
theorem unique {x y z : R} {s : S} (top : Top N A d)
    (mx : x ∈ A) (my : y ∈ A) (mz : z ∈ A) (sz : s ∈ N z)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (px : Pure N A d x s) (py : Pure N A d y s) : False := by
  obtain ⟨U,tu,nu,hx⟩ := pure_set top mx px
  obtain ⟨V,tv,nv,hy⟩ := pure_set top my py
  let W := U ∪ V
  have sub : W ⊆ A := union_subset tu.1.1 tv.1.1
  have no : s ∉ W.biUnion N := by simp [W,union_biUnion,nu,nv]
  have out : ∀ r, s ∈ N r → r ∉ W := fun r h m => no (mem_biUnion.mpr ⟨r,m,h⟩)
  have tw := join top tu tv (proper_of_miss sub mz (out z sz))
  have small : insert x (insert y W) ⊂ A :=
    proper_of_miss (insert_subset_iff.mpr ⟨mx,insert_subset_iff.mpr ⟨my,sub⟩⟩)
      mz (by simp [zx,zy,out z sz])
  have inc : (insert x (insert y W)).biUnion N ⊆ insert s (W.biUnion N) := by
    rw [biUnion_insert,biUnion_insert]
    have u : U.biUnion N ⊆ W.biUnion N := biUnion_subset_biUnion_of_subset_left N subset_union_left
    have v : V.biUnion N ⊆ W.biUnion N := biUnion_subset_biUnion_of_subset_left N subset_union_right
    exact union_subset (Subset.trans hx (insert_subset_insert s u))
      (union_subset (Subset.trans hy (insert_subset_insert s v)) (subset_insert _ _))
  have b := (top.2 _ small).trans (Nat.add_le_add_right (card_le_card inc) d)
  rw [card_insert_of_notMem (show x ∉ insert y W by simp [xy,out x px.1]),
    card_insert_of_notMem (out y py.1),card_insert_of_notMem no] at b
  have t : W.card = (W.biUnion N).card + d := tw.2
  omega

/-- The numerical step of the incidence count. b counts two-slot groups,
r ordinary one-slot groups, a preassigned marks, and D is the deficiency.
Every row unsheltered by a preassigned mark or a single free contact
must be charged to an ordinary group. -/
theorem charges {b r a D n free ordinary spent singles clean : ℕ}
    (size : n = 2*b+r+a+D) (entries : 3*n = free+ordinary+spent)
    (ports : free+singles ≤ 8*b) (low : ordinary ≤ 3*r)
    (used : spent ≤ 6*a) (rest : n ≤ clean+singles+spent)
    (pay : clean ≤ 2*r) :
    4*D ≤ r+8*a ∧ (4*D = r+8*a → ordinary = 3*r) := by omega


theorem deficiency_floor {p t D : ℕ} (seven : 7 ≤ t)
    (ky : 6*t ≤ 4*p+2) (matched : p ≤ t+D) : 3 ≤ D := by omega

theorem first_step {m F U b r D : ℕ}
    (marks : U+2*F ≤ 2*m) (flex : b ≤ F) (rows : 2*b+r+D ≤ U)
    (capacity : 3*D ≤ 2*b) (floor : 3 ≤ D) (small : m ≤ 17) :
    r < 4*D ∧ D ≤ 4 ∧ (D = 4 → (b = 6 ∨ b = 7) ∧ F ≤ 9) := by omega

/-- After the first strict decrease, the second cannot stall below
eighteen cliques. The bounds on lost contacts and compulsory marks are
proved in the accompanying note. -/
theorem second_step {m F U b B r a : ℕ}
    (small : m ≤ 17) (marks : U+2*F ≤ 2*m) (flex : b ≤ F)
    (first : b = 6 ∨ b = 7) (maxF : F ≤ 9)
    (once : a ≤ 1) (rows : 2*B+r+a+3+2 ≤ U)
    (capacity : 9 ≤ 2*B+3*a)
    (lost : 8*(b-1-B) ≤ 2*b-12+4 + 3*(U-(2*B+r+a+3+2)) + 2*(r+8*a-12))
    (stall : 12 ≤ r+8*a)
    (anchors : b = 6 → U ≥ 20 → r ≤ (2*m-2*F-U)+3*(F-b)) :
    False := by
  have big : 20 ≤ U := by
    rcases first with e|e <;> by_cases h : B ≥ 5 <;> omega
  have six : b = 6 := by omega
  have bound := anchors six big
  omega

#print axioms witness
#print axioms exposed
#print axioms unique
#print axioms charges
#print axioms first_step
#print axioms second_step
end TripleDeficit
