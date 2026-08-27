/- 

Formalising Mathematics: Project 2
Compactness and Separation in Point-set Topology

We prove four basic results about compact and Hausdorff topological spaces:

Theorem 1: If X is Hausdorff, A ⊆ X is compact, then A is closed

Theorem 2: If f : X → Y is a continuous bijection, Y Hausdorff, X compact, then f is a homeomorphism.

Theorem 3: If f : X → Y is continuous, Y Hausdorff, X compact, then f is a closed map.

Theorem 4: If X is Hausdorff and compact, then X is regular.

Author: Zach Ojakli
Date: 27 February 2026

References:
[1] J.R. Munkres. Topology. Pearson modern classic. Pearson Education International, 2000.

-/

import Mathlib.Tactic
import Mathlib.Topology.Basic
open Set
 
/-- Given A ⊂ X where X is Hausdorff and any point x ∉ A,
for each y ∈ A, we obtain disjoint open sets containing
x and y, respectively.
Used in proofs of Theorem 1 and Theorem 4.  -/
lemma hausdorff_sets
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} {x : X} (hx : x ∉ A) :
    ∀ y ∈ A, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint U V := by

  intro y hy -- y : X and hy says y ∈ A
  have hxy : x ≠ y := by
    intro h1 -- h1 is x=y, Goal is False
    have hxA : x ∈ A := by simpa [h1] using hy 
    exact hx hxA -- hx and hxA are logical negations of each other
  --use t2_separation to apply Hausdorff condition for the points x, y
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdis⟩ := t2_separation hxy
  exact ⟨V, hVo, hyV, U, hUo, hxU, hdis⟩

/-- Given a compact subset A ⊆ X and open cover given by
an open set containing each y ∈ A, extract a finite 
subcover using compactness. 
Used in proofs of Theorem 1 and Theorem 4. -/
lemma finite_subcover
    {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsCompact A)
    (V : (y : X) → y ∈ A → Set X)
    (hyV : (y : X) → (a : y ∈ A) → y ∈ V y a)
    (hVo : (y : X) → (hy : y ∈ A) →  IsOpen (V y hy)) :
    ∃ s : Finset A, A ⊆ ⋃ i ∈ s, V i.1 i.2 := by

  -- hcover says A is covered by the sets V 
  have hcover : A ⊆ ⋃ i : A, V i.1 i.2 := by
    intro y hy -- y ∈ X, hy says y ∈ A
    rw [mem_iUnion] -- changes goal to ∃ i, y ∈ V i.1 i.2 (used rw?)
    refine ⟨⟨y, hy⟩, ?_⟩ -- chooses i to be y, i.e. rewrite goal to be y ∈ V y hy 
    -- close goal with hyV by applying y ∈ X and a proof y ∈ A (given by hy)
    exact hyV y hy
  -- extract finite subcover with elim_finite_subcover - see report for details
  -- finSetY is the finite subset of points of A (our indexing set for the cover is points in A)
  -- finCoverY is the proof that A is covered by this finite subcover
  obtain ⟨finSetY, finCoverY⟩ := hA.elim_finite_subcover (fun i : A => V i.1 i.2) 
        (fun i => hVo i.1 i.2) hcover
  exact ⟨finSetY, finCoverY⟩

/-- Given a point x ∈ X and finite collection of sets each containing x,
the intersection of these sets is open and contains x.
Used in proofs of Theorem 1 and Theorem 4. -/
lemma finite_intersection_open
    {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X}
    (U : (y : X) → y ∈ A → Set X)
    (hUo : (y : X) →  (hy : y ∈ A) → IsOpen (U y hy))
    (hxU : (y : X) → (hy : y ∈ A) → x ∈ U y hy)
    (s : Finset A) :
    IsOpen (⋂ i ∈ s, U i.1 i.2) ∧ x ∈ (⋂ i ∈ s, U i.1 i.2) := by

  constructor -- split "and" in the goal into two goals
  -- Lemma saying finite intersection of open sets is open (used exact?)
  · exact isOpen_biInter_finset (fun i _ => hUo i.1 i.2)
  -- change goal from x ∈ (⋂ i ∈ s, U i.1 i.2) to statement
  -- ∀ (i : X) (i1 : i ∈ A) ⟨i, ...⟩ ∈ s → x ∈ U i.1 i.2 (used simp?)
  · simp only [iInter_coe_set, mem_iInter]
    intro i1 i2 _ -- obtain hypotheses for the 3 conditions listed above
    exact hxU i1 i2 -- apply hypothesis hxU with conditions i1 : X and i2 : i1 ∈ A

/-- The finite intersection of the sets containing U and the finite 
union of the sets covering A are disjoint.
Used in proofs of Theorem 1 and Theorem 4. -/
lemma disjoint_inter_union
    {X : Type*} {A : Set X}
    (U V : (y : X) → y ∈ A → Set X)
    (s : Finset A)
    (hdis : (y : X) → (hy : y ∈ A) → Disjoint (U y hy) (V y hy)) :
    Disjoint (⋂ i ∈ s, U i.1 i.2) (⋃ i ∈ s, V i.1 i.2) := by
  
  rw [disjoint_left] -- apply definition of disjoint (used rw?)
  intro z hzI hzU -- obtain: z ∈ X, hzI : z ∈ ⋂ i ∈ s, U i.1 i.2, hzU : z ∈ ⋃ i ∈ s, V i.1 i.2
  -- says z ∈ U i.1 i.2 for all i since it is in the intersection
  have hzI' : (i : A) → i ∈ s → z ∈ U i.1 i.2 := by
    simpa [mem_iInter] using hzI -- apply definition of intersection (used simp?)
  -- See report for details on nested union. 
  -- apply definition of union, i.e. ∃ i, z ∈ ⋃ (_ : i ∈ s), V i.1 i.2 (used rw?)
  rw[mem_iUnion] at hzU 
  -- extract the element i ∈ A and the proof hi which says z ∈ ⋃ (_ : i ∈ s), V i.1 i.2
  rcases hzU with ⟨i, hi⟩ 
  -- apply definition of union, i.e. ∃ (_ : i ∈ s), z ∈ V i.1 i.2 (used rw?)
  rw [mem_iUnion] at hi 
  -- extract his (proof that i ∈ s) and hzVi (proof that z ∈ V i.1 i.2) from hi
  obtain ⟨his, hzVi⟩ := hi 
  -- obtain z ∈ U i.1 i.2 from hzI'
  have hzUi : z ∈ U i.1 i.2 := hzI' i his
  -- Now, have z ∈ U i.1 i.2 and z ∈ V i.1 i.2 
  -- Also, hdis says U i.1 i.2 and V i.1 i.2 are disjoint, so grind completes the goal.
  grind

/-- Theorem 1. If X is a Hausdorff space and A ⊆ X is compact, then A is closed. -/
theorem compact_subset_of_hausdorff_closed
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsCompact A) :
    IsClosed A := by
  
  -- change goal: ∀ x ∈ Aᶜ, ∃ t ⊆ Aᶜ with t open, x ∈ t (used rw?)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx  -- x ∈ X and hx says x ∈ Aᶜ 
  -- Invoke lemma to obtain hausA: ∀ y ∈ A, ∃ U, V open, disjoint with x ∈ U, y ∈ V.
  have hausA := hausdorff_sets hx
  -- unwrap hausA: 
  -- If y ∈ X and hy is a proof y ∈ A, then we have:
  -- V y hy, U y hy ⊆ X. hVo y hy is a proof that V is open, hUo y hy is a proof that U is open,
  -- hyV y hy is a proof that y ∈ V y hy, hyU is a proof x ∈ U y hy
  -- hdis is a proof that U y hy and V y hy are disjoint
  choose V hVo hyV U hUo hxU hdis using hausA 
  -- extract finite subcover using finite_subcover lemma
  -- finSetA is a finite set of points in A, finCoverA is a proof that the sets V y hy cover A
  obtain ⟨finSetA,finCoverA⟩ := finite_subcover hA V hyV hVo
  -- invoke lemma to show intersection of sets U y hy are open
  obtain interOpen := finite_intersection_open U hUo hxU finSetA
  -- invoke lemma to show intersection of U sets and union of V sets are disjoint
  have disj := disjoint_inter_union U V finSetA hdis
  -- show that the finite intersection of the sets U i.1 i.2 is a subset of Aᶜ
  have hAc : (⋂ i ∈ finSetA, U i.1 i.2) ⊆ Aᶜ := by
    grind
  -- close goal using all hypotheses.
  -- i.e. the finite intersection of the sets U i.1 i.2 is s.t. t ⊆ Aᶜ, t is open, x ∈ t
  exact ⟨⋂ i ∈ finSetA, U i.1 i.2, hAc, interOpen.1, interOpen.2⟩

/-- Any closed subset of a compact space is compact. -/
lemma closed_subset_compact 
    {X : Type*} [TopologicalSpace X] [CompactSpace X] 
    {Y : Set X} (hY : IsClosed Y) : 
    IsCompact Y := by 
  exact hY.isCompact --lemma is built into definition of compactness (used exact?)

/-- If f: X → Y is continuous, X is compact, then the image of f is compact. -/
lemma compact_image_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    IsCompact (range f) := by
  
  rw [isCompact_iff_finite_subcover] -- apply definition of compact (used rw?)
  -- s is indexing set, U is a function from s to Set X, 
  -- hU is proof U i open for all i, hcov says the U i cover range f
  -- goal is ∃ t, range f ⊆ ⋃ i ∈ t, U i
  intro s U hU hcov 
  -- pull back the covering of f(X) to a covering of X.
  have hcov2 : (univ : Set X) ⊆ ⋃ i, f ⁻¹' (U i) := by
    intro x hx -- x ∈ X, hx says x ∈ univ
    have hxrange : f x ∈ range f := ⟨x, rfl⟩
    have : f x ∈ ⋃ i, U i := hcov hxrange -- f x ∈ ∪ U i, by definition of covering.
    -- apply definitions to close goal (used simp?)
    -- mem_preimage says f x ∈ U i ↔ x ∈ f⁻¹' U i
    simpa [mem_iUnion, mem_preimage] using this
  -- each f ⁻¹' (U i) is open by definition of continuity
  have hU' : ∀ i, IsOpen (f ⁻¹' (U i)) := by
    intro i
    exact hf.isOpen_preimage (U i) (hU i) -- definition of continuity
  -- univ is compact since X is assumed to be a compact space
  have hcomp : IsCompact (univ : Set X) := isCompact_univ
  -- extract finite subcover of X. See report for details.
  obtain ⟨finSetX, hfin⟩ := hcomp.elim_finite_subcover (fun i : s => f ⁻¹' (U i))
      (fun i => hU' i)
      hcov2
  -- f(X) is covered by the finite collection of the U i 
  have hcov3 : range f ⊆ ⋃ i ∈ finSetX, U i := by
    intro y hy -- y ∈ Y, hy says y ∈ range f
    rcases hy with ⟨x, rfl⟩ -- extract x ∈ X such that f x = y
    have hx : x ∈ (univ : Set X) := by trivial
    apply hfin at hx -- change hx to x ∈ ⋃ i ∈ finSetX, f ⁻¹' U i
    rcases hx with ⟨i, hi, hix⟩ -- extract i ∈ finSetX s.t. x ∈ f⁻¹' U i 
    aesop -- aesop is able to conclude that f x ∈ ⋃ i ∈ finSetX, U i
  -- close goal by choosing t := finSetX (used exact?) 
  exact ⟨finSetX, hcov3⟩ 

/-- Related lemma to the above which states if f: X → Y is continuous,
U ⊆ X is compact, then f(U) is compact. 
Used in Theorem 2. -/
lemma compact_image_compact_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f)
    {U : Set X} (hU : IsCompact U) :
    IsCompact (f '' U) := by
  
  -- obtain that U is of type CompactSpace. (used AI - see report)
  haveI _ : CompactSpace (↥U) := isCompact_iff_compactSpace.mp hU
  -- define a function g from U to Y by g(x) := f(x).
  let g : (↥U) → Y := fun x => f x
  -- g = f ∘ ι where ι: U → X is inclusion
  have ctsg : Continuous g := by
    -- f is continuous, so reduce goal to show ι continuous (used apply?). 
    refine Continuous.comp' hf ?_ 
    -- lemma saying inclusion map to subtype is continuous (used exact?).
    exact continuous_subtype_val 
  -- range g is compact by previous lemma
  have cmpRange : IsCompact (range g) := compact_image_compact ctsg
  -- show g(X)= f(U)
  have hrange : range g = f '' U := by
    ext y -- change goal to y ∈ range g ↔ y ∈ f '' U
    constructor
    · rintro ⟨x, rfl⟩ -- intro hypothesis x ∈ U s.t. g x = y, change goal to g x ∈ f '' U
      exact ⟨x.1, x.2, rfl⟩ -- proof that x is s.t. x ∈ U and g x = g x (rfl)
    · rintro ⟨x, hxU, rfl⟩ -- intro hypothesis x ∈ U s.t. f x = y, change goal to f x ∈ range g
      exact ⟨⟨x, hxU⟩ , rfl⟩ -- proof that x ∈ U is s.t. g x = f x.
  -- use range g = f '' U and IsCompact (range g) to show IsCompact (f '' U)
  simpa [hrange] using cmpRange

/-- Theorem 2. If f: X → Y is continuous and bijective, X is compact,
Y is Hausdorff, then X is homeomorphic to Y.
We write that the set (X ≃ₜ Y) is nonempty. -/
theorem bij_cts_compact_hausdorff_homeo
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hbij : Function.Bijective f) :
    Nonempty (X ≃ₜ Y) := by

  -- refine goal to showing f is a closed map (used AI - see report)
  refine ⟨ (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf ?_⟩
  change IsClosedMap f -- equivalent expression for the goal
  intro U hU -- U is a Set X and hU says U is closed. Goal is IsClosed (f '' U)
  have cmpU : IsCompact U := closed_subset_compact hU -- apply lemma to obtain U is compact
  -- apply lemma to show f '' U is compact
  have cmpfU : IsCompact (f '' U) := compact_image_compact_subset hf cmpU
  -- apply Theorem 1 to show f '' U is closed.
  exact compact_subset_of_hausdorff_closed cmpfU

/-- Theorem 3. If f : X → Y is continuous, X is compact, and Y is Hausdorff,
then f is a closed map. -/
theorem continuous_closedMap_of_compact_hausdorff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    IsClosedMap f := by

  intro U hU -- U is a Set X, hU says U is closed. Goal is IsClosed (f '' U)
  -- closed subset of compact space is compact
  have cmpU : IsCompact U := closed_subset_compact (X := X) (Y := U) hU
  -- image of a compact set under a continuous map is compact
  have cmpfU : IsCompact (f '' U) := compact_image_compact_subset (X := X) (Y := Y) hf cmpU
  -- compact subset of a Hausdorff space is closed
  have clfU : IsClosed (f '' U) := compact_subset_of_hausdorff_closed (X := Y) (A := f '' U) cmpfU
  exact clfU -- clfU is precisely the goal

/-- A topological space X is regular if for every A ⊆ X closed and x ∉ A,
there exist open sets U, V ⊆ X such that x ∈ U, A ⊆ V, U ∩ V = ∅. -/
def IsReg (X : Type*) [TopologicalSpace X] : Prop :=
  (A : Set X) →  (x : X) → 
  IsClosed A → x ∉ A →
  ∃ U V : Set X,
  IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ A ⊆ V ∧ Disjoint U V

/-- Theorem 4. Compact Hausdorff spaces are regular. -/
theorem compact_hausdorff_isReg
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsReg X := by
  -- A is a Set X, hAcl says A is closed, hxA says x ∉ A.
  -- goal is show ∃ U, V disjoint, open with x ∈ U, A ⊆ V. 
  intro A x hAcl hxA
  have hAcmp : IsCompact A := closed_subset_compact hAcl -- A is compact by lemma
  have hausA := hausdorff_sets hxA -- obtain separating sets for each y ∈ A by lemma
  choose V hVo hyV U hUo hxU hdis using hausA -- unpack hausA
  -- extract finite subcover from sets V i.1 i.2
  obtain ⟨finSetA, finCoverA⟩ := finite_subcover hAcmp V hyV hVo
  -- hinter says intersection of U i.1 i.2 sets is open and x ∈ ⋂ i ∈ finSetA, U i.1 i.2
  have hinter := finite_intersection_open U hUo hxU finSetA
  --define sets U', V' which we use to prove the theorem
  let U' : Set X := ⋂ i ∈ finSetA, U i.1 i.2
  let V' : Set X := ⋃ i ∈ finSetA, V i.1 i.2
  have hVopen : IsOpen V' := by
    --unpack nested union as before
    refine isOpen_iUnion ?_ -- goal becomes ∀ (i : ↑A), IsOpen (⋃ (_ : i ∈ finSetA), V ↑i ⋯)
    intro i
    refine isOpen_iUnion ?_ -- goal becomes i ∈ finSetA → IsOpen (V ↑i ⋯)
    intro hi
    exact hVo i.1 i.2
  have hUopen : IsOpen U' := hinter.1 -- hinter shows that U' is open
  have hxU' : x ∈ U' := hinter.2 -- hinter shows that x ∈ U'
  have hAV : A ⊆ V' := by 
    simpa [V'] using finCoverA -- proved by the fact that V sets cover A
  have disj : Disjoint U' V' := by
    exact disjoint_inter_union  U V finSetA hdis -- U', V' disjoint by lemma
  exact ⟨U', V', hUopen, hVopen, hxU', hAV, disj⟩  -- apply all hypotheses to close goal

#lint



    