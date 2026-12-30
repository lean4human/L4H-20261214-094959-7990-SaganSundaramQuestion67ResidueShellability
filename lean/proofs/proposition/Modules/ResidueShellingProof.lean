-- The nonpure shelling argument adapts work from trureturing's
-- D5/S3/Combinatorics/Poset/ProperOrderComplexShelling.lean.
-- Upstream: https://github.com/the-omega-institute/trureturing
-- Revision: 2e5364ac04902f849b037b8fbfacb407b4783c81
-- Copyright the trureturing contributors.
-- SPDX-License-Identifier: Apache-2.0 (adapted portions)
-- The saturated-path exchange below allows chains of different lengths.
import Target
import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCompletion
import D5.S3.Combinatorics.Poset.ProperOrderComplexShelling
import Mathlib.Order.PiLex

section

-- Adapted for nonpure complexes from the trureturing recursive atom ordering
-- and proper order complex proofs, under the Apache License, Version 2.0.

open Finset IntervalCoverPaths RecursiveAtomShelling

namespace ResidueShelling

variable {α : Type*} [PartialOrder α]

private theorem cover_not_le {x a b : α} (ha : x ⋖ a) (hb : x ⋖ b) (hne : a ≠ b) :
    ¬ a ≤ b :=
  fun h => (hb.eq_or_eq ha.le h).elim ha.lt.ne.symm hne

private def append {x y z : α} (c : SaturatedChain x y) (d : SaturatedChain y z) :
    SaturatedChain x z :=
  match c with
  | .nil _ => d
  | .cons h tail => .cons h (append tail d)

private theorem vertices_append_right {x y z : α}
    (c : SaturatedChain x y) (d : SaturatedChain y z) :
    chainVertices d ⊆ chainVertices (append c d) := by
  induction c with
  | nil => exact Set.Subset.rfl
  | cons h c ih =>
    change chainVertices d ⊆ chainVertices (.cons h (append c d))
    rw [chainVertices_cons]
    exact (ih d).trans (Set.subset_insert _ _)

/-- Start at the first vertex of a path belonging to a set that contains
its endpoint. This suffix retains every vertex in the intersection. -/
private theorem first_common_suffix {x y : α} (c : SaturatedChain x y)
    (s : Set α) (hy : y ∈ s) :
    ∃ u ∈ s, ∃ d : SaturatedChain u y, u ∈ chainVertices c ∧
      (∀ v ∈ chainVertices c, v ∈ s → v ∈ chainVertices d) := by
  induction c with
  | nil x => exact ⟨x, hy, .nil x, left_mem _, fun _ hv _ => hv⟩
  | @cons x a y h c ih =>
    by_cases hx : x ∈ s
    · exact ⟨x, hx, .cons h c, left_mem _, fun _ hv _ => hv⟩
    · obtain ⟨u, hu, d, huc, hkeep⟩ := ih hy
      simp only [chainVertices_cons]
      refine ⟨u, hu, d, Set.mem_insert_of_mem _ huc, ?_⟩
      intro v hv hvs
      exact hkeep v ((Set.mem_insert_iff.mp hv).resolve_left
        (fun hvx => hx (hvx ▸ hvs))) hvs

private theorem vertices_append {x y z : α}
    (c : SaturatedChain x y) (d : SaturatedChain y z) :
    chainVertices (append c d) = chainVertices c ∪ chainVertices d := by
  induction c with
  | nil =>
    rw [chainVertices_nil]
    exact (Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (left_mem d))).symm
  | cons h c ih =>
    change chainVertices (.cons h (append c d)) = chainVertices (.cons h c) ∪ chainVertices d
    rw [chainVertices_cons, chainVertices_cons, ih, Set.insert_union]

omit [PartialOrder α] in
private theorem insert_diff_insert_singleton {x w : α} {s t : Set α}
    (hne : w ≠ x) (hdiff : s \ t = {w}) :
    insert x s \ insert x t = {w} := by
  ext v
  have he := Set.ext_iff.mp hdiff v
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
  by_cases hv : v = x
  · subst v
    simp [hne.symm]
  · simpa [hv] using he

/-- The later path loses a single vertex absent from the earlier path,
and the path that effects the change precedes the later path. -/
theorem pairwise_path_shelling_nonpure [Finite α] (order : CoverOrder α) (root : List α)
    {x t : α} (rao : IsRAOFrom order root x) (C D : SaturatedChain x t)
    (hCD : pathCode order root C < pathCode order root D) :
    ∃ E : SaturatedChain x t, pathCode order root E < pathCode order root D ∧
      ∃ w ∈ chainVertices D, w ∉ chainVertices C ∧
        chainVertices D \ chainVertices E = {w} := by
  induction D generalizing root with
  | nil =>
    have he := eq_nil _ C
    exact (lt_irrefl _ (he ▸ hCD)).elim
  | @cons x b t hb D ih =>
    cases C with
    | nil => exact (hb.lt.not_ge D.le).elim
    | @cons _ a _ ha C =>
      cases rao with
      | node children promote exchange =>
        let A : Covers x := ⟨a, ha⟩
        let B : Covers x := ⟨b, hb⟩
        change (order root x A :: pathCode order (x :: root) C) <
          (order root x B :: pathCode order (x :: root) D) at hCD
        by_cases hab : a = b
        · subst a
          have htail : pathCode order (x :: root) C < pathCode order (x :: root) D := by
            apply List.lex_cons_iff.mp
            exact hCD
          obtain ⟨E, hE, w, hwD, hwC, hdiff⟩ := ih _ (children B) C htail
          have hwx : w ≠ x := fun hwx => hb.lt.not_ge (hwx ▸ (vertices_le D hwD).1)
          simp only [chainVertices_cons]
          refine ⟨.cons hb E, ?_, w, Set.mem_insert_of_mem _ hwD, ?_, ?_⟩
          · exact List.Lex.cons hE
          · exact fun hw => (Set.mem_insert_iff.mp hw).elim hwx hwC
          · simpa only [chainVertices_cons] using insert_diff_insert_singleton hwx hdiff
        have hAneB : order root x A ≠ order root x B :=
          fun h => hab (congrArg Subtype.val ((order root x).injective h))
        have hAB : order root x A < order root x B :=
          lt_of_le_of_ne (List.head_le_of_lt hCD) hAneB
        have hbC : b ∉ chainVertices C :=
          fun h => cover_not_le ha hb hab (vertices_le C h).1
        cases D with
        | nil => exact (cover_not_le ha hb hab C.le).elim
        | @cons _ d _ hd D =>
          let dCover : Covers b := ⟨d, hd⟩
          by_cases hp : Promoted order root B dCover
          · obtain ⟨k, hk, hkd⟩ := hp
            obtain ⟨between⟩ := nonempty_saturatedChain hkd.le
            have hbn : b ∉ chainVertices between := fun h =>
              cover_not_le k.property hb
                (fun he => (ne_of_lt hk) (congrArg (order root x) (Subtype.ext he)))
                ((vertices_le between h).1)
            have hbD : b ∉ chainVertices D :=
              fun h => hd.lt.not_ge (vertices_le D h).1
            have hsegments : b ∉ chainVertices (append between D) := by
              rw [vertices_append]
              exact fun h => h.elim hbn hbD
            refine ⟨.cons k.property (append between D), List.Lex.rel hk,
              b, by simp, ?_, ?_⟩
            · rw [chainVertices_cons]
              exact fun h => (Set.mem_insert_iff.mp h).elim hb.lt.ne.symm hbC
            · simp only [chainVertices_cons]
              refine insert_diff_insert_singleton hb.lt.ne.symm ?_
              ext v
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | hv, h⟩
                · rfl
                · exact (h (vertices_append_right between D hv)).elim
              · rintro rfl
                exact ⟨Or.inl rfl, hsegments⟩
          · obtain ⟨y, hyC, suffix, hyD, hkeep⟩ :=
              first_common_suffix (.cons hd D) (chainVertices C) (right_mem_chainVertices C)
            have hay : a < y := lt_of_le_of_ne (vertices_le C hyC).1
              (fun h => cover_not_le hb ha (Ne.symm hab) (h ▸ (vertices_le (.cons hd D) hyD).1))
            have hby : b < y := lt_of_le_of_ne (vertices_le (.cons hd D) hyD).1
              (fun h => hbC (h ▸ hyC))
            obtain ⟨z, hz, hzy⟩ := exchange A B y hAB hay hby
            obtain ⟨segment⟩ := nonempty_saturatedChain hzy
            let D' : SaturatedChain b t := .cons z.property (append segment suffix)
            have hD' : pathCode order (x :: root) D' <
                pathCode order (x :: root) (.cons hd D) := List.Lex.rel (promote B z dCover hz hp)
            obtain ⟨E, hE, w, hwD, hwD', hdiff⟩ := ih _ (children B) D' hD'
            have hwx : w ≠ x :=
              fun h => hb.lt.not_ge (h ▸ (vertices_le (.cons hd D) hwD).1)
            simp only [chainVertices_cons]
            refine ⟨.cons hb E, List.Lex.cons hE, w, Set.mem_insert_of_mem _
              (by simpa only [chainVertices_cons] using hwD), ?_, ?_⟩
            · intro hw
              have hwC := (Set.mem_insert_iff.mp hw).resolve_left hwx
              apply hwD'
              change w ∈ chainVertices (.cons z.property (append segment suffix))
              rw [chainVertices_cons]
              exact Set.mem_insert_of_mem _ (vertices_append_right segment suffix (hkeep w hwD hwC))
            · simpa only [chainVertices_cons] using insert_diff_insert_singleton hwx hdiff

variable [BoundedOrder α] [Finite α] [DecidableEq α]

private noncomputable def verticesFinset {x y : α} (C : SaturatedChain x y) : Finset α :=
  (Set.toFinite (chainVertices C)).toFinset

omit [BoundedOrder α] [DecidableEq α] in
@[simp]
private theorem mem_verticesFinset {x y w : α} {C : SaturatedChain x y} :
    w ∈ verticesFinset C ↔ w ∈ chainVertices C := Set.Finite.mem_toFinset _

/-- The vertices on a saturated bottom-to-top path other than its endpoints. -/
private noncomputable def properVertices (C : SaturatedChain (⊥ : α) ⊤) : Finset α :=
  ((verticesFinset C).erase ⊥).erase ⊤

private theorem mem_properVertices {v : α} {C : SaturatedChain (⊥ : α) ⊤} :
    v ∈ properVertices C ↔ v ∈ chainVertices C ∧ ⊥ < v ∧ v < ⊤ := by
  simp only [properVertices, Finset.mem_erase, mem_verticesFinset, lt_iff_le_and_ne, bot_le,
    le_top, true_and]
  constructor
  · rintro ⟨ht, hb, hv⟩
    exact ⟨hv, Ne.symm hb, ht⟩
  · rintro ⟨hv, hb, ht⟩
    exact ⟨ht, Ne.symm hb, hv⟩

omit [Finite α] [DecidableEq α] in
private theorem endpoints_mem (C : SaturatedChain (⊥ : α) ⊤) :
    (⊥ : α) ∈ chainVertices C ∧ (⊤ : α) ∈ chainVertices C := by
  exact ⟨left_mem C, right_mem_chainVertices C⟩

private theorem exists_containing_path {F : Finset α} (hF : IsChain (· ≤ ·) (↑F : Set α) ∧ ∀ v ∈ F, ⊥ < v ∧ v < ⊤) :
    ∃ C : SaturatedChain (⊥ : α) ⊤, F ⊆ properVertices C := by
  obtain ⟨s, hs, hsub⟩ := hF.1.exists_maxChain
  have hm : IsIntervalMaxChain (⊥ : α) ⊤ s :=
    ⟨fun _ _ => ⟨bot_le, le_top⟩, hs.1, fun {_} _ hchain hst => (hs.2 hchain hst).ge⟩
  obtain ⟨C, hC, _⟩ := (intervalMaxChain_iff bot_le s).mp hm
  exact ⟨C, fun v hv => mem_properVertices.mpr
    ⟨hC.symm ▸ hsub (show v ∈ (↑F : Set α) from hv), hF.2 v hv⟩⟩

private theorem properVertices_injective :
    Function.Injective (properVertices (α := α)) := by
  intro C D h
  obtain ⟨E, _, hu⟩ := (intervalMaxChain_iff bot_le (chainVertices C)).mp
    (maximal_vertices C)
  refine (hu C rfl).trans (hu D ?_).symm
  change chainVertices D = chainVertices C
  symm
  ext v
  by_cases hb : v = ⊥
  · subst v
    exact iff_of_true (endpoints_mem C).1 (endpoints_mem D).1
  by_cases ht : v = ⊤
  · subst v
    exact iff_of_true (endpoints_mem C).2 (endpoints_mem D).2
  have hp : ⊥ < v ∧ v < ⊤ :=
    ⟨lt_of_le_of_ne bot_le (Ne.symm hb), lt_of_le_of_ne le_top ht⟩
  simpa only [mem_properVertices, hp.1, hp.2, and_true] using
    (Finset.ext_iff.mp h v)

private theorem properVertices_pairwise
    (order : CoverOrder α) (rao : IsRAOFrom order [] (⊥ : α))
    (C D : SaturatedChain (⊥ : α) ⊤) (hCD : pathCode order [] C < pathCode order [] D) :
    ∃ E : SaturatedChain (⊥ : α) ⊤, pathCode order [] E < pathCode order [] D ∧
      ∃ w ∈ properVertices D \ properVertices C,
        properVertices D \ properVertices E = {w} := by
  obtain ⟨E, hE, w, hwD, hwC, hdiff⟩ := pairwise_path_shelling_nonpure order [] rao C D hCD
  have hproper : ⊥ < w ∧ w < ⊤ :=
    ⟨lt_of_le_of_ne bot_le (fun h => hwC (h ▸ (endpoints_mem C).1)),
     lt_of_le_of_ne le_top (fun h => hwC (h.symm ▸ (endpoints_mem C).2))⟩
  refine ⟨E, hE, w, Finset.mem_sdiff.mpr
    ⟨mem_properVertices.mpr ⟨hwD, hproper⟩, fun h => hwC (mem_properVertices.mp h).1⟩, ?_⟩
  ext v
  have he := Set.ext_iff.mp hdiff v
  simp only [Set.mem_sdiff, Set.mem_singleton_iff] at he
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_properVertices]
  constructor
  · rintro ⟨⟨hvD, hv⟩, hn⟩
    exact he.mp ⟨hvD, fun hvE => hn ⟨hvE, hv⟩⟩
  · rintro rfl
    exact ⟨⟨hwD, hproper⟩, fun h => (he.mpr rfl).2 h.1⟩

def properFace (F : Finset α) : Prop :=
  IsChain (· ≤ ·) (F : Set α) ∧ ∀ v ∈ F, ⊥ < v ∧ v < ⊤

private theorem properVertices_face (C : SaturatedChain (⊥ : α) ⊤) :
    properFace (properVertices C) :=
  ⟨(maximal_vertices C).2.1.mono (fun _ h => (mem_properVertices.mp h).1),
    fun _ h => (mem_properVertices.mp h).2⟩

private theorem properVertices_maximal (C : SaturatedChain (⊥ : α) ⊤) :
    Maximal properFace (properVertices C) := by
  refine ⟨properVertices_face C, fun {F} hF hCF => ?_⟩
  have hinsert : IsChain (· ≤ ·) (insert (⊥ : α) (insert ⊤ (F : Set α))) :=
    (hF.1.insert fun _ _ _ => Or.inr le_top).insert fun _ _ _ => Or.inl bot_le
  have hsub : chainVertices C ⊆ insert (⊥ : α) (insert ⊤ (F : Set α)) := by
    intro v hv
    by_cases hb : v = ⊥
    · exact Set.mem_insert_iff.mpr (Or.inl hb)
    by_cases ht : v = ⊤
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl ht)))
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr
      (hCF (mem_properVertices.mpr
        ⟨hv, lt_of_le_of_ne bot_le (Ne.symm hb), lt_of_le_of_ne le_top ht⟩)))))
  have hmax := (maximal_vertices C).2.2 (fun _ _ => ⟨bot_le, le_top⟩) hinsert hsub
  exact fun v hv => mem_properVertices.mpr
    ⟨hmax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hv)), hF.2 v hv⟩

private noncomputable def properFacetEquiv :
    SaturatedChain (⊥ : α) ⊤ ≃ {F : Finset α // Maximal properFace F} :=
  Equiv.ofBijective
    (fun C => ⟨properVertices C, properVertices_maximal C⟩)
    ⟨fun _ _ h => properVertices_injective (congrArg Subtype.val h), fun F => by
      obtain ⟨C, hC⟩ := exists_containing_path F.property.1
      exact ⟨C, Subtype.ext (Finset.Subset.antisymm
        ((F.property.2 (properVertices_face C)) hC) hC)⟩⟩

theorem nonpureShellingOfRAO (order : CoverOrder α) (rao : IsRAOFrom order [] (⊥ : α)) :
    ∃ m : ℕ, ∃ facets : Fin m ≃ {F : Finset α // Maximal properFace F},
      ∀ ⦃i j : Fin m⦄, i < j →
        ∃ l < j, ∃ w ∈ (facets j).val \ (facets i).val,
          (facets j).val \ (facets l).val = {w} := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let P := SaturatedChain (⊥ : α) ⊤
  let : Finite P := Finite.of_injective (properVertices (α := α)) properVertices_injective
  let : Fintype P := Fintype.ofFinite P
  let : LinearOrder P := LinearOrder.lift' (pathCode order []) (pathCode_injective order [])
  let e : Fin (Fintype.card P) ≃o P := Fintype.orderIsoFinOfCardEq P rfl
  refine ⟨Fintype.card P, e.toEquiv.trans properFacetEquiv, ?_⟩
  intro i j hij
  have hcodes : pathCode order [] (e i) < pathCode order [] (e j) := e.strictMono hij
  obtain ⟨E, hE, w, hw, hdiff⟩ := properVertices_pairwise order rao (e i) (e j) hcodes
  refine ⟨e.symm E, e.symm_apply_lt.mpr hE, w, hw, ?_⟩
  change properVertices (e j) \ properVertices (e (e.symm E)) = {w}
  rw [e.apply_symm_apply]
  exact hdiff

end ResidueShelling
end

section

open Finset Function

namespace ResidueShelling

abbrev Part := SaganSundaramQ67OrderedPartition
abbrev Proper := SaganSundaramQ67ProperPart

def block {n d r : ℕ} (P : Part n d r) (j : Fin P.blockCount) : Finset (Fin n) :=
  univ.filter (fun x => P.blockOf x = j)

theorem mem_block {n d r : ℕ} (P : Part n d r) (j : Fin P.blockCount) (x : Fin n) :
    x ∈ block P j ↔ P.blockOf x = j := by
  simp [block]

theorem block_nonempty {n d r : ℕ} (P : Part n d r) (j : Fin P.blockCount) :
    (block P j).Nonempty := by
  obtain ⟨x, hx⟩ := P.onto j
  exact ⟨x, (mem_block P j x).mpr hx⟩

theorem part_ext {n d r : ℕ} {P Q : Part n d r} (h : ∀ x, (P.blockOf x).val = (Q.blockOf x).val) :
    P = Q := by
  obtain ⟨a, ha, p, hp, hp'⟩ := P
  obtain ⟨b, hb, q, hq, hq'⟩ := Q
  change ∀ x, (p x).val = (q x).val at h
  have hbound : ∀ i : ℕ, i < a ↔ i < b := by
    intro i
    constructor
    · intro hi
      obtain ⟨x, hx⟩ := hp ⟨i, hi⟩
      rw [← show (p x).val = i from congrArg Fin.val hx, h x]
      exact (q x).isLt
    · intro hi
      obtain ⟨x, hx⟩ := hq ⟨i, hi⟩
      rw [← show (q x).val = i from congrArg Fin.val hx, ← h x]
      exact (p x).isLt
  have hab : a = b := by
    have h₁ := hbound a
    have h₂ := hbound b
    omega
  subst b
  have hpq : p = q := funext (fun x => Fin.ext (h x))
  subst q
  rfl

instance {n d r : ℕ} : Finite (Part n d r) :=
  Finite.of_injective
    (fun P => fun x => (⟨(P.blockOf x).val, (P.blockOf x).isLt.trans_le (by
      simpa using Fintype.card_le_of_surjective _ P.onto)⟩ : Fin n))
    (fun _ _ h => part_ext (fun x => congrArg Fin.val (congrFun h x)))

theorem part_count_le {n d r : ℕ} (P : Part n d r) : P.blockCount ≤ n := by
  simpa using Fintype.card_le_of_surjective _ P.onto

private theorem fin_mono_bijection_id {k : ℕ} {f : Fin k → Fin k}
    (hm : Monotone f) (hs : Surjective f) : f = id := by
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, rfl⟩
  have hstrict := hm.strictMono_of_injective hb.1
  have hle (x : Fin k) : x ≤ f x := by
    obtain ⟨i, hi⟩ := x
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < k := by omega
      have h' := hstrict (show (⟨i, hi'⟩ : Fin k) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)
      change (f ⟨i, hi'⟩).val < (f ⟨i+1, hi⟩).val at h'
      change i+1 ≤ (f ⟨i+1, hi⟩).val
      have hl : i ≤ (f ⟨i, hi'⟩).val := ih hi'
      omega
  have hsum : ∑ i : Fin k, (f i).val = ∑ i : Fin k, i.val :=
    (Equiv.ofBijective f hb).sum_comp Fin.val
  funext x
  apply Fin.ext
  by_contra hn
  have hlt : x.val < (f x).val := lt_of_le_of_ne (hle x) (Ne.symm hn)
  have hh := Finset.sum_lt_sum (s := (univ : Finset (Fin k)))
    (f := fun i => i.val) (g := fun i => (f i).val)
    (fun i _ => hle i) ⟨x, mem_univ _, hlt⟩
  exact (ne_of_lt hh) hsum.symm

theorem refines_count_le {n d r : ℕ} {P Q : Part n d r} (h : saganSundaramQ67Refines P Q) :
    Q.blockCount ≤ P.blockCount := by
  obtain ⟨f, _, hf, _⟩ := h
  simpa using Fintype.card_le_of_surjective f hf

theorem eq_of_refines_of_count {n d r : ℕ} {P Q : Part n d r}
    (h : saganSundaramQ67Refines P Q) (hc : P.blockCount = Q.blockCount) : P = Q := by
  obtain ⟨f, hm, hs, he⟩ := h
  let g : Fin P.blockCount → Fin P.blockCount := fun i => (f i).cast hc.symm
  have hms : Monotone g := fun i j hij => hm hij
  have hss : Surjective g := fun y => by
    obtain ⟨i, hi⟩ := hs (y.cast hc)
    refine ⟨i, Fin.ext ?_⟩
    change (f i).val = y.val
    exact congrArg Fin.val hi
  apply part_ext
  intro x
  have hfixed := congrArg Fin.val (congrFun (fin_mono_bijection_id hms hss) (P.blockOf x))
  exact hfixed.symm.trans (congrArg Fin.val (he x))

instance {n d r : ℕ} : PartialOrder (Part n d r) where
  le := saganSundaramQ67Refines
  le_refl _ := ⟨id, monotone_id, surjective_id, fun _ => rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    obtain ⟨f, hmf, hsf, hf⟩ := h₁
    obtain ⟨g, hmg, hsg, hg⟩ := h₂
    exact ⟨g ∘ f, hmg.comp hmf, hsg.comp hsf, fun x => by simp only [comp_apply, hf, hg]⟩
  le_antisymm _ _ h₁ h₂ :=
    eq_of_refines_of_count h₁ ((refines_count_le h₂).antisymm (refines_count_le h₁))

theorem count_lt_of_lt {n d r : ℕ} {P Q : Part n d r} (h : P < Q) :
    Q.blockCount < P.blockCount :=
  lt_of_le_of_ne (refines_count_le h.le) (fun he => h.ne (eq_of_refines_of_count h.le he.symm))

theorem fiber_disjoint {n d r : ℕ} {P : Part n d r} {i j : Fin P.blockCount} (h : i ≠ j) :
    Disjoint (block P i) (block P j) := by
  refine disjoint_left.mpr fun x hi hj => h ?_
  exact ((mem_block P i x).mp hi).symm.trans ((mem_block P j x).mp hj)

theorem block_coarsen {n d r : ℕ} {P Q : Part n d r}
    {f : Fin P.blockCount → Fin Q.blockCount} (hf : ∀ x, f (P.blockOf x) = Q.blockOf x)
    (j : Fin Q.blockCount) :
    block Q j = (univ.filter (fun i => f i = j)).biUnion (block P) := by
  ext x
  simp only [mem_block, mem_biUnion, mem_filter, mem_univ, true_and]
  rw [← hf]
  constructor
  · intro h
    exact ⟨P.blockOf x, h, rfl⟩
  · rintro ⟨i, hi, he⟩
    rw [he, hi]

end ResidueShelling
end

section

open Finset Function Rossi

namespace ResidueShelling

abbrev period (d r : ℕ) : ℕ := d / Nat.gcd d r

theorem period_gt_one {d r : ℕ} (hr : 0 < r) (hrd : r < d) : 1 < period d r := by
  have hpos : 0 < Nat.gcd d r := Nat.gcd_pos_of_pos_right _ hr
  have hlt := (Nat.le_of_dvd hr (Nat.gcd_dvd_right d r)).trans_lt hrd
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_left d r)
  change 1 < d / Nat.gcd d r
  by_contra! h'
  have hle := Nat.mul_le_mul_right (Nat.gcd d r) h'
  rw [h, one_mul] at hle
  exact hlt.not_ge hle

theorem residue_cancel {d r a b : ℕ} (hd : 0 < d) :
    (r * a ≡ r * b [MOD d]) ↔ (a ≡ b [MOD period d r]) := by
  refine ⟨fun h => h.cancel_left_div_gcd hd, fun h => ?_⟩
  have he := h.mul_left' (Nat.gcd d r)
  change _ ≡ _ [MOD Nat.gcd d r * (d / Nat.gcd d r)] at he
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d r)] at he
  have he' := he.mul_left (r / Nat.gcd d r)
  rwa [← mul_assoc, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d r)] at he'

def fiber {k l : ℕ} (f : Fin k → Fin l) (j : Fin l) : Finset (Fin k) :=
  univ.filter (fun i => f i = j)

theorem card_group {n d r l : ℕ} (P : Part n d r) (f : Fin P.blockCount → Fin l) (j : Fin l) :
    ((fiber f j).biUnion (block P)).card ≡ r * (fiber f j).card [MOD d] := by
  have hh := Nat.ModEq.sum (s := fiber f j) (f := fun i => (block P i).card)
    (g := fun _ => r) (fun i _ => by
      change (block P i).card % d = r % d
      exact (Nat.mod_mod (block P i).card d).symm.trans (congrArg (· % d) (P.blockSize_mod i)))
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hh
  rw [card_biUnion fun i _ j' _ h => fiber_disjoint h]
  exact hh

theorem quotient_fiber_mod {n d r : ℕ} (hd : 0 < d) (hrd : r < d)
    {P Q : Part n d r} {f : Fin P.blockCount → Fin Q.blockCount}
    (hf : ∀ x, f (P.blockOf x) = Q.blockOf x) (j : Fin Q.blockCount) :
    (fiber f j).card ≡ 1 [MOD period d r] := by
  apply (residue_cancel hd).mp
  have h₁ := card_group P f j
  change ((fiber f j).biUnion (block P)).card % d = _ at h₁
  have he : (fiber f j).biUnion (block P) = block Q j := (block_coarsen hf j).symm
  rw [he, show (block Q j).card % d = r from Q.blockSize_mod j] at h₁
  change r * (fiber f j).card % d = (r * 1) % d
  rw [mul_one, Nat.mod_eq_of_lt hrd]
  exact h₁.symm

def coarsen {n d r l : ℕ} (P : Part n d r) (hl : 0 < l)
    (f : Fin P.blockCount → Fin l) (hs : Surjective f) (hrd : r < d)
    (hw : ∀ j, (fiber f j).card ≡ 1 [MOD period d r]) : Part n d r where
  blockCount := l
  blockCount_pos := hl
  blockOf := f ∘ P.blockOf
  onto := hs.comp P.onto
  blockSize_mod j := by
    have he : (univ.filter (fun x => f (P.blockOf x) = j)) =
        (fiber f j).biUnion (block P) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, fiber, mem_block]
      constructor
      · intro hx
        exact ⟨P.blockOf x, hx, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    change (univ.filter (fun x => f (P.blockOf x) = j)).card % d = r
    rw [he]
    have hh := (card_group P f j).trans ((residue_cancel (by omega)).mpr (hw j))
    change _ = (r * 1) % d at hh
    simpa only [mul_one, Nat.mod_eq_of_lt hrd] using hh

theorem le_coarsen {n d r l : ℕ} (P : Part n d r) (hl : 0 < l)
    (f : Fin P.blockCount → Fin l) (hm : Monotone f) (hs : Surjective f) (hrd : r < d)
    (hw : ∀ j, (fiber f j).card ≡ 1 [MOD period d r]) :
    P ≤ coarsen P hl f hs hrd hw :=
  ⟨f, hm, hs, fun _ => rfl⟩

private theorem factor_unique {n d r : ℕ} (P : Part n d r) {l : ℕ}
    {f g : Fin P.blockCount → Fin l} (h : ∀ x, f (P.blockOf x) = g (P.blockOf x)) :
    f = g :=
  funext fun j => by
    obtain ⟨x, hx⟩ := P.onto j
    exact hx ▸ h x

theorem refines_iff_factor {n d r : ℕ} (P : Part n d r)
    {Q R : Part n d r} {f : Fin P.blockCount → Fin Q.blockCount}
    {g : Fin P.blockCount → Fin R.blockCount}
    (hf : ∀ x, f (P.blockOf x) = Q.blockOf x) (hg : ∀ x, g (P.blockOf x) = R.blockOf x) :
    Q ≤ R ↔ ∃ t : Fin Q.blockCount → Fin R.blockCount,
      Monotone t ∧ Surjective t ∧ ∀ i, t (f i) = g i := by
  constructor
  · rintro ⟨t, itm, its, it⟩
    refine ⟨t, itm, its, fun i => ?_⟩
    have he : t ∘ f = g := factor_unique P (fun x => by simp only [comp_apply, hf, it, hg])
    exact congrFun he i
  · rintro ⟨t, itm, its, ht⟩
    exact ⟨t, itm, its, fun x => by rw [← hf, ← hg, ht]⟩

noncomputable def upperMap {n d r : ℕ} (P : Part n d r) (hrd : r < d)
    (Q : Set.Ici P) : Rossi.RemainderOne.Partition (period d r) P.blockCount := by
  let f := Classical.choose Q.property
  have h := Classical.choose_spec Q.property
  have hc : Q.val.blockCount - 1 + 1 = Q.val.blockCount :=
    Nat.sub_add_cancel Q.val.blockCount_pos
  let q : OrderedPartition P.blockCount :=
    ⟨Q.val.blockCount - 1, fun i => (f i).cast hc.symm,
      fun j => by
        obtain ⟨i, hi⟩ := h.2.1 (j.cast hc)
        refine ⟨i, Fin.ext ?_⟩
        change (f i).val = j.val
        exact congrArg Fin.val hi⟩
  refine ⟨q, fun j => ?_⟩
  have he : Rossi.RemainderOne.block q j = fiber f (j.cast hc) := by
    ext i
    change i ∈ univ.filter (fun i => q.blockOf i = j) ↔ _
    simp only [fiber, mem_filter, mem_univ, true_and]
    change (f i).cast hc.symm = j ↔ f i = j.cast hc
    constructor <;> intro hi
    · apply Fin.ext
      change (f i).val = j.val
      exact congrArg Fin.val hi
    · apply Fin.ext
      change (f i).val = j.val
      exact congrArg Fin.val hi
  rw [he]
  exact quotient_fiber_mod (by omega) hrd h.2.2 _

noncomputable def upperInverse {n d r : ℕ} (P : Part n d r) (hrd : r < d)
    (Q : Rossi.RemainderOne.Partition (period d r) P.blockCount) : Part n d r :=
  coarsen P (Nat.succ_pos _) Q.val.blockOf Q.val.onto hrd Q.property

theorem upperMap_count {n d r : ℕ} {P : Part n d r} (hrd : r < d) (Q : Set.Ici P) :
    (upperMap P hrd Q).val.separators + 1 = Q.val.blockCount := by
  change Q.val.blockCount - 1 + 1 = Q.val.blockCount
  have := Q.val.blockCount_pos
  omega

theorem upperMap_eval {n d r : ℕ} {P : Part n d r} (hrd : r < d) (Q : Set.Ici P)
    (x : Fin n) :
    ((upperMap P hrd Q).val.blockOf (P.blockOf x)).val = (Q.val.blockOf x).val :=
  by
    unfold upperMap
    exact congrArg Fin.val ((Classical.choose_spec Q.property).2.2 x)

theorem upperInverse_le {n d r : ℕ} {P : Part n d r} (hrd : r < d)
    (Q : Rossi.RemainderOne.Partition (period d r) P.blockCount) (hm : Monotone Q.val.blockOf) :
    P ≤ upperInverse P hrd Q :=
  le_coarsen P _ _ hm Q.val.onto hrd Q.property

def discreteRossi {k : ℕ} (hk : 0 < k) :
    OrderedPartition k :=
  ⟨k-1, Fin.cast (by omega), fun j => ⟨j.cast (by omega), Fin.ext rfl⟩⟩

theorem discreteRossi_valid {k m : ℕ} (hk : 0 < k) :
    Rossi.RemainderOne.Valid m (discreteRossi hk) := by
  intro j
  have he : Rossi.RemainderOne.block (discreteRossi hk) j =
      {j.cast (by change k - 1 + 1 = k; omega)} := by
    ext x
    simp only [Rossi.RemainderOne.block, mem_filter, mem_univ, true_and, mem_singleton]
    constructor <;> intro h
    · apply Fin.ext
      change x.val = j.val
      exact congrArg Fin.val h
    · apply Fin.ext
      change x.val = j.val
      exact congrArg Fin.val h
  rw [he, card_singleton]

theorem discreteRossi_le_iff {k m : ℕ} (hk : 0 < k)
    (Q : Rossi.RemainderOne.Partition m k) :
    (⟨discreteRossi hk, discreteRossi_valid hk⟩ : Rossi.RemainderOne.Partition m k) ≤ Q ↔
      Monotone Q.val.blockOf := by
  rw [Rossi.RemainderOne.le_iff]
  constructor
  · rintro ⟨f, hmono, _, hf⟩ x y h
    rw [← hf x, ← hf y]
    exact hmono h
  · intro hmono
    let f : Fin ((discreteRossi hk).separators+1) → Fin (Q.val.separators+1) :=
      fun i => Q.val.blockOf (i.cast (by change k - 1 + 1 = k; omega))
    refine ⟨f, fun _ _ h => hmono h, fun j => ?_, fun p => ?_⟩
    · obtain ⟨i, hi⟩ := Q.val.onto j
      exact ⟨i.cast (by change k = k - 1 + 1; omega), hi⟩
    · change Q.val.blockOf (Fin.cast (Nat.sub_add_cancel hk) (Fin.cast (Nat.sub_add_cancel hk).symm p)) =
        Q.val.blockOf p
      rfl

private theorem ordered_ext {k : ℕ} {A B : OrderedPartition k}
    (hc : A.separators = B.separators)
    (h : ∀ x, (A.blockOf x).val = (B.blockOf x).val) : A = B := by
  cases A with
  | mk a f hf =>
    cases B with
    | mk b g hg =>
      change a = b at hc
      subst b
      have hfg : f = g := funext fun x => Fin.ext (h x)
      subst g
      rfl

theorem upperMap_monotone {n d r : ℕ} {P : Part n d r} (hrd : r < d) (Q : Set.Ici P) :
    Monotone (upperMap P hrd Q).val.blockOf :=
  by
    intro a b hab
    change (Classical.choose Q.property a).val ≤ (Classical.choose Q.property b).val
    exact (Classical.choose_spec Q.property).1 hab

noncomputable def upperEquiv {n d r : ℕ} (P : Part n d r) (hrd : r < d) :
    Set.Ici P ≃o Set.Ici
      (⟨discreteRossi P.blockCount_pos, discreteRossi_valid P.blockCount_pos⟩ :
        Rossi.RemainderOne.Partition (period d r) P.blockCount) where
  toFun Q := ⟨upperMap P hrd Q, (discreteRossi_le_iff _ _).mpr (upperMap_monotone hrd Q)⟩
  invFun Q := ⟨upperInverse P hrd Q.val,
    upperInverse_le hrd Q.val ((discreteRossi_le_iff _ _).mp Q.property)⟩
  left_inv := by
    intro Q
    exact Subtype.ext (part_ext (upperMap_eval hrd Q))
  right_inv := by
    intro Q
    apply Subtype.ext
    apply Subtype.ext
    apply ordered_ext
    · unfold upperMap
      change (Q.val.val.separators + 1) - 1 = Q.val.val.separators
      omega
    · intro j
      obtain ⟨x, rfl⟩ := P.onto j
      exact upperMap_eval hrd _ x
  map_rel_iff' := by
    intro A B
    change upperMap P hrd A ≤ upperMap P hrd B ↔ A.val ≤ B.val
    rw [Rossi.RemainderOne.le_iff, MergesAdjacent]
    let f : Fin P.blockCount → Fin A.val.blockCount :=
      fun j => ((upperMap P hrd A).val.blockOf j).cast (upperMap_count hrd A)
    let g : Fin P.blockCount → Fin B.val.blockCount :=
      fun j => ((upperMap P hrd B).val.blockOf j).cast (upperMap_count hrd B)
    rw [refines_iff_factor P (f := f) (g := g)
      (fun x => Fin.ext (upperMap_eval hrd A x))
      (fun x => Fin.ext (upperMap_eval hrd B x))]
    let e := Fin.castOrderIso (upperMap_count hrd A)
    let e' := Fin.castOrderIso (upperMap_count hrd B)
    constructor
    · rintro ⟨t, hm, hs, ht⟩
      refine ⟨e' ∘ t ∘ e.symm, e'.monotone.comp (hm.comp e.symm.monotone),
        e'.surjective.comp (hs.comp e.symm.surjective), fun j => ?_⟩
      change e' (t (e.symm (e _))) = e' _
      rw [e.symm_apply_apply, ht]
    · rintro ⟨t, hm, hs, ht⟩
      refine ⟨e'.symm ∘ t ∘ e, e'.symm.monotone.comp (hm.comp e.monotone),
        e'.symm.surjective.comp (hs.comp e.surjective), fun j => ?_⟩
      change e'.symm (t (f j)) = _
      rw [ht]
      exact e'.symm_apply_apply _

end ResidueShelling
end

section

open Finset Function

namespace ResidueShelling

variable {n d r u : ℕ}

def collapseIndex (k : ℕ) (j : Fin k) (hu : 0 < u) (x : Fin (k + u - 1)) : Fin k :=
  ⟨if x.val < j.val then x.val else if x.val < j.val + u then j.val else x.val - (u - 1), by
    split
    · have := j.isLt
      omega
    · split
      · exact j.isLt
      · have := x.isLt
        omega⟩

theorem collapseIndex_mono (k : ℕ) (j : Fin k) (hu : 0 < u) :
    Monotone (collapseIndex k j hu) := by
  intro a b hab
  change a.val ≤ b.val at hab
  change (collapseIndex k j hu a).val ≤ (collapseIndex k j hu b).val
  unfold collapseIndex
  dsimp
  by_cases ha : a.val < j.val <;> by_cases hb : b.val < j.val <;>
    by_cases ha' : a.val < j.val + u <;> by_cases hb' : b.val < j.val + u <;>
    simp only [ha, hb, ha', hb', ite_true, ite_false] <;> omega

noncomputable def splitEquiv (P : Part n d r) (j : Fin P.blockCount) (w : Fin u → ℕ)
    (hcard : ∑ i, w i = (block P j).card) :
    ↥(block P j) ≃ (Σ i : Fin u, Fin (w i)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simpa using hcard.symm)

def keepIndex (k : ℕ) (j : Fin k) (hu : 0 < u) (i : Fin k) : Fin (k + u - 1) :=
  ⟨if i.val < j.val then i.val else i.val + (u - 1), by
    have := i.isLt
    split <;> omega⟩

def splitIndex (k : ℕ) (j : Fin k) (hu : 0 < u) (i : Fin u) : Fin (k + u - 1) :=
  ⟨j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩

theorem collapse_keep (k : ℕ) (j : Fin k) (hu : 0 < u) (i : Fin k) (hne : i ≠ j) :
    collapseIndex k j hu (keepIndex k j hu i) = i := by
  apply Fin.ext
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  change (if _ then _ else if _ then _ else _) = i.val
  simp only [keepIndex]
  by_cases h : i.val < j.val
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h,
      ite_eq_right (show ¬ i.val + (u - 1) < j.val by omega),
      ite_eq_right (show ¬ i.val + (u - 1) < j.val + u by omega), Nat.add_sub_cancel]

theorem collapse_split (k : ℕ) (j : Fin k) (hu : 0 < u) (i : Fin u) :
    collapseIndex k j hu (splitIndex k j hu i) = j := by
  apply Fin.ext
  change (if _ then _ else if _ then _ else _) = j.val
  change (if j.val + i.val < j.val then _ else if j.val + i.val < j.val + u then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by have := i.isLt; omega)]

theorem splitIndex_inj (k : ℕ) (j : Fin k) (hu : 0 < u) :
    Injective (splitIndex k j hu) := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change j.val + a.val = j.val + b.val at hh
  omega

theorem index_cases (k : ℕ) (j : Fin k) (hu : 0 < u) (x : Fin (k + u - 1)) :
    (∃ i : Fin k, i ≠ j ∧ keepIndex k j hu i = x) ∨
      ∃ i : Fin u, splitIndex k j hu i = x := by
  by_cases ha : x.val < j.val
  · let i : Fin k := ⟨x.val, ha.trans j.isLt⟩
    refine Or.inl ⟨i, fun h => ha.ne (congrArg Fin.val h), Fin.ext ?_⟩
    exact ite_eq_left ha
  · by_cases hb : x.val < j.val + u
    · let i : Fin u := ⟨x.val - j.val, by omega⟩
      exact Or.inr ⟨i, Fin.ext (by change j.val + (x.val - j.val) = x.val; omega)⟩
    · have hx := x.isLt
      let i : Fin k := ⟨x.val - (u - 1), by omega⟩
      have hi : j.val < i.val := by dsimp [i]; omega
      refine Or.inl ⟨i, fun h => hi.ne.symm (congrArg Fin.val h), Fin.ext ?_⟩
      change (if i.val < j.val then i.val else i.val + (u-1)) = x.val
      rw [ite_eq_right (by omega)]
      dsimp [i]
      omega

noncomputable def splitLabel (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card) (x : Fin n) :
    Fin (P.blockCount + u - 1) :=
  if h : P.blockOf x = j then
    splitIndex P.blockCount j hu ((splitEquiv P j w hw) ⟨x, (mem_block P j x).mpr h⟩).1
  else keepIndex P.blockCount j hu (P.blockOf x)

theorem collapse_splitLabel (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card) (x : Fin n) :
    collapseIndex P.blockCount j hu (splitLabel P j hu w hw x) = P.blockOf x := by
  unfold splitLabel
  split
  · rename_i h
    rw [collapse_split, h]
  · exact collapse_keep _ _ _ _ (by assumption)

private noncomputable def splitFiberEquiv (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card) (i : Fin u) :
    ↥(univ.filter (fun x => splitLabel P j hu w hw x = splitIndex P.blockCount j hu i)) ≃ Fin (w i) := by
  classical
  let e := splitEquiv P j w hw
  have hblock (x : Fin n) (hx : splitLabel P j hu w hw x = splitIndex P.blockCount j hu i) :
      x ∈ block P j := by
    apply (mem_block P j x).mpr
    rw [← collapse_splitLabel P j hu w hw x, hx, collapse_split]
  have hfirst (x : Fin n) (hx : splitLabel P j hu w hw x = splitIndex P.blockCount j hu i) :
      (e ⟨x, hblock x hx⟩).1 = i := by
    have hb := (mem_block P j x).mp (hblock x hx)
    rw [splitLabel, dite_eq_left hb] at hx
    exact splitIndex_inj _ _ _ hx
  let U := ↥(univ.filter (fun x => splitLabel P j hu w hw x = splitIndex P.blockCount j hu i))
  let V := {a : Sigma (fun z => Fin (w z)) // a.1 = i}
  let e₁ : U ≃ V :=
    ⟨fun x => ⟨e ⟨x, hblock x (mem_filter.mp x.property).2⟩,
        hfirst x (mem_filter.mp x.property).2⟩,
      fun a => ⟨(e.symm a.val).val, by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hb := (mem_block P j _).mp (e.symm a.val).property
        rw [splitLabel, dite_eq_left hb]
        change splitIndex P.blockCount j hu (e (e.symm a.val)).1 = _
        rw [e.apply_symm_apply, a.property]⟩,
      fun x => Subtype.ext
        (congrArg (fun z : ↥(block P j) => z.val)
          (e.symm_apply_apply ⟨x, hblock x (mem_filter.mp x.property).2⟩)),
      fun a => Subtype.ext (e.apply_symm_apply _)⟩
  let e₂ : V ≃ Fin (w i) := by
    let project (a : V) : Fin (w i) := a.val.2.cast (congrArg w a.property)
    refine ⟨project, fun x => ⟨⟨i, x⟩, rfl⟩, ?_, fun _ => rfl⟩
    · rintro ⟨⟨a, b⟩, hab⟩
      change a = i at hab
      subst a
      rfl
  exact e₁.trans e₂

theorem splitFiber_card (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card) (i : Fin u) :
    (univ.filter (fun x => splitLabel P j hu w hw x = splitIndex P.blockCount j hu i)).card =
      w i := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_congr (splitFiberEquiv P j hu w hw i)

theorem keepFiber (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card) (i : Fin P.blockCount)
    (hi : i ≠ j) :
    (univ.filter (fun x => splitLabel P j hu w hw x = keepIndex P.blockCount j hu i)) =
      block P i := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_block]
  constructor
  · intro h
    rw [← collapse_splitLabel P j hu w hw x, h, collapse_keep _ _ _ _ hi]
  · intro h
    rw [splitLabel, dite_eq_right (h ▸ hi), h]

noncomputable def splitBlock (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card)
    (hpos : ∀ i, 0 < w i) (hres : ∀ i, w i % d = r) : Part n d r where
  blockCount := P.blockCount + u - 1
  blockCount_pos := by have := P.blockCount_pos; omega
  blockOf := splitLabel P j hu w hw
  onto x := by
    have hne : (univ.filter (fun a => splitLabel P j hu w hw a = x)).Nonempty := by
      apply card_pos.mp
      rcases index_cases P.blockCount j hu x with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
      · rw [keepFiber P j hu w hw i hi]
        exact card_pos.mpr (block_nonempty P i)
      · rw [splitFiber_card]
        exact hpos i
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (mem_filter.mp ha).2⟩
  blockSize_mod x := by
    rcases index_cases P.blockCount j hu x with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · rw [keepFiber P j hu w hw i hi]
      exact P.blockSize_mod i
    · rw [splitFiber_card]
      exact hres i

theorem splitBlock_le (P : Part n d r) (j : Fin P.blockCount) (hu : 0 < u)
    (w : Fin u → ℕ) (hw : ∑ i, w i = (block P j).card)
    (hpos : ∀ i, 0 < w i) (hres : ∀ i, w i % d = r) :
    splitBlock P j hu w hw hpos hres ≤ P :=
  ⟨collapseIndex P.blockCount j hu, collapseIndex_mono P.blockCount j hu,
    fun i => by
      obtain ⟨a,rfl⟩ := P.onto i
      exact ⟨splitLabel P j hu w hw a, collapse_splitLabel P j hu w hw a⟩,
    collapse_splitLabel P j hu w hw⟩

end ResidueShelling
end

-- ResidueLocal
section



open OrderIso

namespace ResidueShelling

abbrev Completed (n d r : ℕ) := WithBot (WithTop (Part n d r))

private def withTopIci {α : Type*} [PartialOrder α] (p : α) :
    WithTop (Set.Ici p) ≃o Set.Ici (p : WithTop α) where
  toFun q :=
    match q with
    | ⊤ => ⟨⊤, show (p : WithTop α) ≤ ⊤ from le_top⟩
    | (a : Set.Ici p) => ⟨(a.val : WithTop α), WithTop.coe_le_coe.mpr a.property⟩
  invFun q := by
    rcases q with ⟨q, hq⟩
    cases q with
    | top => exact ⊤
    | coe q => exact WithTop.some (⟨q, WithTop.coe_le_coe.mp hq⟩ : Set.Ici p)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨x, hx⟩; cases x <;> rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | top =>
      cases b with
      | top => exact iff_of_true le_rfl le_rfl
      | coe b =>
        change (⊤ : WithTop α) ≤ (b.val : WithTop α) ↔ (⊤ : WithTop (Set.Ici p)) ≤ (b : WithTop (Set.Ici p))
        simp
    | coe a =>
      cases b with
      | top => exact iff_of_true (show (a.val : WithTop α) ≤ ⊤ from le_top) (show (a : WithTop (Set.Ici p)) ≤ ⊤ from le_top)
      | coe b =>
        change (a.val : WithTop α) ≤ (b.val : WithTop α) ↔
          (a : WithTop (Set.Ici p)) ≤ (b : WithTop (Set.Ici p))
        rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
        rfl

private theorem ici_covBy {α : Type*} [PartialOrder α] {p : α} (a b : Set.Ici p) :
    a ⋖ b ↔ a.val ⋖ b.val := by
  constructor
  · intro h
    refine ⟨h.lt, fun {x} hx hy => ?_⟩
    let x' : Set.Ici p := ⟨x, a.property.trans hx.le⟩
    exact h.2 (c := x') hx hy
  · intro h
    exact ⟨h.lt, fun _ hax hxb => h.2 hax hxb⟩

theorem local_native {n d r : ℕ} (hr : 0 < r) (hrd : r < d) (P : Part n d r) :
    AtomOrdering.Local (P : WithTop (Part n d r)) := by
  intro a b q ha hb hne haq hbq
  let Q : Rossi.RemainderOne.Partition (period d r) P.blockCount :=
    ⟨discreteRossi P.blockCount_pos, discreteRossi_valid P.blockCount_pos⟩
  let e := ((withTopIci P).symm.trans (upperEquiv P hrd).withTopCongr).trans (withTopIci Q)
  let a₀ : Set.Ici (P : WithTop (Part n d r)) := ⟨a, ha.lt.le⟩
  let b₀ : Set.Ici (P : WithTop (Part n d r)) := ⟨b, hb.lt.le⟩
  let q₀ : Set.Ici (P : WithTop (Part n d r)) := ⟨q, ha.lt.le.trans haq⟩
  let p₀ : Set.Ici (P : WithTop (Part n d r)) := ⟨P, show (P : WithTop (Part n d r)) ≤ P from le_rfl⟩
  have hp : (e p₀).val = (Q : WithTop (Rossi.RemainderOne.Partition (period d r) P.blockCount)) :=
    congrArg Subtype.val (e.map_bot)
  have ha' := (ici_covBy (e p₀) (e a₀)).mp
    ((apply_covBy_apply_iff e).mpr ((ici_covBy p₀ a₀).mpr ha))
  have hb' := (ici_covBy (e p₀) (e b₀)).mp
    ((apply_covBy_apply_iff e).mpr ((ici_covBy p₀ b₀).mpr hb))
  rw [hp] at ha' hb'
  have hn : (e a₀).val ≠ (e b₀).val :=
    fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨z, haz, hbz, hzq⟩ :=
    Rossi.RemainderOne.local_semimodular_withTop (by have := period_gt_one hr hrd; omega)
      ha' hb' hn (e.monotone (show a₀ ≤ q₀ from haq)) (e.monotone (show b₀ ≤ q₀ from hbq))
  let z' : Set.Ici (Q : WithTop (Rossi.RemainderOne.Partition (period d r) P.blockCount)) :=
    ⟨z, ha'.lt.le.trans haz.lt.le⟩
  have haz' := (ici_covBy (e a₀) z').mpr haz
  have hbz' := (ici_covBy (e b₀) z').mpr hbz
  refine ⟨(e.symm z').val, (ici_covBy a₀ _).mp ?_, (ici_covBy b₀ _).mp ?_, ?_⟩
  · exact (apply_covBy_apply_iff e).mp (by simpa only [e.apply_symm_apply] using haz')
  · exact (apply_covBy_apply_iff e).mp (by simpa only [e.apply_symm_apply] using hbz')
  · have hle := e.symm.monotone (show z' ≤ e q₀ from hzq)
    rw [e.symm_apply_apply] at hle
    exact hle

theorem local_above_bottom {n d r : ℕ} (hr : 0 < r) (hrd : r < d)
    (p : Completed n d r) (hp : ⊥ < p) : AtomOrdering.Local p := by
  intro a b y ha hb hn hay hby
  obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.mp hp.ne'
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp ((hp.trans ha.lt).ne')
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp ((hp.trans hb.lt).ne')
  obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.mp ((hp.trans_le (ha.lt.le.trans hay)).ne')
  cases p with
  | top =>
    have h := WithBot.coe_lt_coe.mp ha.lt
    exact (not_lt_of_ge le_top h).elim
  | coe p =>
    obtain ⟨z, haz, hbz, hzy⟩ := local_native hr hrd p
      (WithBot.coe_covBy_coe.mp ha) (WithBot.coe_covBy_coe.mp hb)
      (fun e => hn (congrArg _ e)) (WithBot.coe_le_coe.mp hay) (WithBot.coe_le_coe.mp hby)
    exact ⟨z, WithBot.coe_covBy_coe.mpr haz, WithBot.coe_covBy_coe.mpr hbz,
      WithBot.coe_le_coe.mpr hzy⟩

end ResidueShelling
end

-- ResidueWeights
section


open Finset

namespace ResidueShelling

abbrev stepExcess (d r : ℕ) : ℕ := r / Nat.gcd d r

def excess {n d r : ℕ} (P : Part n d r) (i : Fin P.blockCount) : ℕ :=
  (block P i).card / d

theorem card_block {n d r : ℕ} (P : Part n d r) (i : Fin P.blockCount) :
    (block P i).card = r + d * excess P i := by
  have h := Nat.mod_add_div (block P i).card d
  rw [show (block P i).card % d = r from P.blockSize_mod i] at h
  exact h.symm

theorem stepExcess_pos {d r : ℕ} (hr : 0 < r) : 0 < stepExcess d r :=
  Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right d r)) (Nat.gcd_pos_of_pos_right d hr)

theorem period_mul_residue (d r : ℕ) : period d r * r = d * stepExcess d r := by
  calc
    period d r * r = period d r * (stepExcess d r * Nat.gcd d r) := by
      rw [show stepExcess d r * Nat.gcd d r = r from Nat.div_mul_cancel (Nat.gcd_dvd_right d r)]
    _ = (period d r * Nat.gcd d r) * stepExcess d r := by ac_rfl
    _ = d * stepExcess d r := by
      rw [show period d r * Nat.gcd d r = d from Nat.div_mul_cancel (Nat.gcd_dvd_left d r)]

def packedWeights (r d : ℕ) {l : ℕ} (x : ℕ) (i : Fin l) : ℕ :=
  r + if i.val = 0 then d * x else 0

theorem packedWeights_pos {r d l : ℕ} (hr : 0 < r) (x : ℕ) (i : Fin l) :
    0 < packedWeights r d x i := by simp only [packedWeights]; omega

theorem packedWeights_res {r d l : ℕ} (hrd : r < d) (x : ℕ) (i : Fin l) :
    packedWeights r d x i % d = r := by
  unfold packedWeights
  split
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hrd]
  · simp [Nat.mod_eq_of_lt hrd]

theorem packedWeights_sum {r d l : ℕ} (hl : 0 < l) (x : ℕ) :
    ∑ i : Fin l, packedWeights r d x i = l * r + d * x := by
  unfold packedWeights
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  congr 1
  let i : Fin l := ⟨0, hl⟩
  simp_rw [show ∀ j : Fin l, j.val = 0 ↔ j = i from
    fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩]
  simp [i]

theorem card_fiber_group {n d r l : ℕ} (P : Part n d r) (f : Fin P.blockCount → Fin l)
    (j : Fin l) :
    ((fiber f j).biUnion (block P)).card =
      r * (fiber f j).card + d * ∑ i ∈ fiber f j, excess P i := by
  rw [card_biUnion fun _ _ _ _ h => fiber_disjoint h]
  simp_rw [card_block P, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [mul_comm _ r]
  rfl

theorem total_formula {n d r : ℕ} (P : Part n d r) :
    n = r * P.blockCount + d * ∑ i : Fin P.blockCount, excess P i := by
  classical
  let f : Fin P.blockCount → Fin 1 := fun _ => 0
  have huniv (x : Fin n) : x ∈ (fiber f 0).biUnion (block P) := by
    exact mem_biUnion.mpr ⟨P.blockOf x, by simp [fiber, f], (mem_block _ _ _).mpr rfl⟩
  have he : (fiber f 0).biUnion (block P) = (Finset.univ : Finset (Fin n)) :=
    eq_univ_of_forall huniv
  have hf : fiber f 0 = univ := by ext j; simp [fiber, f]
  have h := card_fiber_group P f 0
  rw [he, hf, card_univ, Fintype.card_fin, card_univ, Fintype.card_fin] at h
  exact h

theorem count_modEq {n d r : ℕ} (hd : 0 < d) (P Q : Part n d r) :
    P.blockCount ≡ Q.blockCount [MOD period d r] := by
  apply (residue_cancel hd).mp
  have ha : n ≡ r * P.blockCount [MOD d] := by
    calc
      n = r * P.blockCount + d * ∑ i : Fin P.blockCount, excess P i := total_formula P
      _ ≡ r * P.blockCount [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr rfl
  have hb : n ≡ r * Q.blockCount [MOD d] := by
    calc
      n = r * Q.blockCount + d * ∑ i : Fin Q.blockCount, excess Q i := total_formula Q
      _ ≡ r * Q.blockCount [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr rfl
  exact ha.symm.trans hb

end ResidueShelling
end

-- ResidueAtoms
section




open Finset AtomOrdering

namespace ResidueShelling

theorem split_weights_card {d r J : ℕ} (_hr : 0 < r) :
    ∑ i : Fin (1 + period d r * (J / stepExcess d r)),
      packedWeights r d (J % stepExcess d r) i = r + d * J := by
  rw [packedWeights_sum (by omega), add_mul, one_mul, add_assoc]
  have he := period_mul_residue d r
  have hj := Nat.mod_add_div J (stepExcess d r)
  rw [mul_right_comm, he, mul_assoc, ← mul_add, add_comm (stepExcess d r * (J / stepExcess d r)), hj]

theorem split_weights_count_gt {d r J : ℕ} (hr : 0 < r) (hrd : r < d)
    (hJ : stepExcess d r ≤ J) :
    1 < 1 + period d r * (J / stepExcess d r) := by
  have h₁ : 0 < period d r := (show 0 < 1 by decide).trans (period_gt_one hr hrd)
  have h₂ : 0 < J / stepExcess d r := Nat.div_pos hJ (stepExcess_pos hr)
  have hh := Nat.mul_pos h₁ h₂
  omega

noncomputable def packedSplit {n d r : ℕ} (P : Part n d r) (i : Fin P.blockCount)
    (hr : 0 < r) (hrd : r < d) : Part n d r :=
  splitBlock P i (show 0 < 1 + period d r * (excess P i / stepExcess d r) by omega)
    (packedWeights r d (excess P i % stepExcess d r))
    ((split_weights_card hr).trans (card_block P i).symm)
    (packedWeights_pos hr _) (packedWeights_res hrd _)

theorem packedSplit_le {n d r : ℕ} (P : Part n d r) (i : Fin P.blockCount)
    (hr : 0 < r) (hrd : r < d) : packedSplit P i hr hrd ≤ P :=
  splitBlock_le P i _ _ _ _ _

theorem packedSplit_lt {n d r : ℕ} (P : Part n d r) (i : Fin P.blockCount)
    (hr : 0 < r) (hrd : r < d) (hJ : stepExcess d r ≤ excess P i) :
    packedSplit P i hr hrd < P := by
  refine lt_of_le_of_ne (packedSplit_le P i hr hrd) fun he => ?_
  have hc := congrArg (fun q : Part n d r => q.blockCount) he
  change P.blockCount + (1 + period d r * (excess P i / stepExcess d r)) - 1 = P.blockCount at hc
  have hh := split_weights_count_gt hr hrd hJ
  omega

theorem atom_excess_lt {n d r : ℕ} {P : Part n d r}
    (hr : 0 < r) (hrd : r < d) (hatom : (⊥ : Completed n d r) ⋖ (P : Completed n d r))
    (i : Fin P.blockCount) : excess P i < stepExcess d r := by
  by_contra! h
  have hlt := packedSplit_lt P i hr hrd h
  have hle : (packedSplit P i hr hrd : Completed n d r) < (P : Completed n d r) :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hlt)
  exact hatom.2 (WithBot.bot_lt_coe _) hle

def swapped {n d r : ℕ} (P : Part n d r) (x y : Fin n) : Part n d r where
  blockCount := P.blockCount
  blockCount_pos := P.blockCount_pos
  blockOf := P.blockOf ∘ Equiv.swap x y
  onto := P.onto.comp (Equiv.swap x y).surjective
  blockSize_mod i := by
    have hset : (univ.filter (fun z : Fin n => P.blockOf ((Equiv.swap x y) z) = i)) =
        (block P i).map (Equiv.swap x y).toEmbedding := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_block, Equiv.toEmbedding_apply]
      constructor
      · intro h
        exact ⟨Equiv.swap x y z, h, by simp⟩
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
    change (univ.filter (fun z : Fin n => P.blockOf ((Equiv.swap x y) z) = i)).card % d = r
    rw [hset, card_map]
    exact P.blockSize_mod i

theorem swapped_refines {n d r : ℕ} {P Q : Part n d r} (h : P ≤ Q) (x y : Fin n)
    (hxy : Q.blockOf x = Q.blockOf y) : swapped P x y ≤ Q := by
  obtain ⟨f, hm, hs, hf⟩ := h
  refine ⟨f, hm, hs, fun z => ?_⟩
  change f (P.blockOf ((Equiv.swap x y) z)) = Q.blockOf z
  rw [hf]
  rcases eq_or_ne z x with rfl | hx
  · simpa only [Equiv.swap_apply_left] using hxy.symm
  rcases eq_or_ne z y with rfl | hy
  · simpa only [Equiv.swap_apply_right] using hxy
  · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

end ResidueShelling
end

-- ResidueAtomOrder
section



open Finset

namespace ResidueShelling

def sizeAt {n d r : ℕ} (P : Part n d r) (i : Fin n) : ℕ :=
  if hi : i.val < P.blockCount then (block P ⟨i.val, hi⟩).card else 0

def atomKey {n d r : ℕ} (P : Part n d r) :
    ℕᵒᵈ ×ₗ (Lex (Fin n → ℕᵒᵈ) ×ₗ Lex (Fin n → ℕ)) :=
  toLex (OrderDual.toDual P.blockCount,
    toLex (toLex (fun i => OrderDual.toDual (sizeAt P i)), toLex (fun x => (P.blockOf x).val)))

theorem atomKey_injective {n d r : ℕ} : Function.Injective (atomKey (n := n) (d := d) (r := r)) := by
  intro A B h
  apply part_ext
  intro x
  exact congrArg (fun k => (ofLex (ofLex (ofLex k).2).2) x) h

theorem atomKey_lt_of_count {n d r : ℕ} {A B : Part n d r}
    (h : B.blockCount < A.blockCount) : atomKey A < atomKey B :=
  Prod.Lex.left _ _ h

theorem atomKey_lt_of_size {n d r : ℕ} {A B : Part n d r}
    (hc : A.blockCount = B.blockCount) (i : Fin n) (hi : sizeAt B i < sizeAt A i)
    (hpre : ∀ j, j < i → sizeAt A j = sizeAt B j) : atomKey A < atomKey B := by
  have hs : toLex (fun j : Fin n => OrderDual.toDual (sizeAt A j)) <
      toLex (fun j : Fin n => OrderDual.toDual (sizeAt B j)) :=
    ⟨i, fun j hj => congrArg OrderDual.toDual (hpre j hj), hi⟩
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact Or.inr ⟨congrArg OrderDual.toDual hc, Prod.Lex.left _ _ hs⟩

theorem atomKey_lt_of_label {n d r : ℕ} {A B : Part n d r}
    (hc : A.blockCount = B.blockCount) (hs : ∀ i, sizeAt A i = sizeAt B i)
    (x : Fin n) (hx : (A.blockOf x).val < (B.blockOf x).val)
    (hpre : ∀ y, y < x → (A.blockOf y).val = (B.blockOf y).val) :
    atomKey A < atomKey B := by
  have hl : toLex (fun z : Fin n => (A.blockOf z).val) <
      toLex (fun z : Fin n => (B.blockOf z).val) :=
    ⟨x, hpre, hx⟩
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine Or.inr ⟨congrArg OrderDual.toDual hc, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨?_,hl⟩)⟩
  exact congrArg toLex (funext fun i => congrArg OrderDual.toDual (hs i))

theorem sizeAt_swapped {n d r : ℕ} (P : Part n d r) (x y i : Fin n) :
    sizeAt (swapped P x y) i = sizeAt P i := by
  unfold sizeAt
  change (if h : i.val < P.blockCount then (block (swapped P x y) ⟨i.val,h⟩).card else 0) = _
  split
  · rename_i hi
    have he : block (swapped P x y) ⟨i.val,hi⟩ = (block P ⟨i.val,hi⟩).map (Equiv.swap x y).toEmbedding := by
      ext z
      rw [mem_block, mem_map]
      change P.blockOf ((Equiv.swap x y) z) = _ ↔ _
      constructor
      · intro h
        exact ⟨Equiv.swap x y z, (mem_block _ _ _).mpr h, by simp⟩
      · rintro ⟨a, ha, rfl⟩
        change P.blockOf ((Equiv.swap x y) ((Equiv.swap x y) a)) = _
        rw [Equiv.swap_apply_self]
        exact (mem_block _ _ _).mp ha
    rw [he, card_map]
  · rfl

theorem swap_key_decreases {n d r : ℕ} (P : Part n d r)
    {x y : Fin n} (hxy : x < y) (hbad : P.blockOf y < P.blockOf x) :
    atomKey (swapped P x y) < atomKey P := by
  apply atomKey_lt_of_label (A := swapped P x y) (B := P) rfl (sizeAt_swapped P x y) x
  · simpa only [swapped, Function.comp_apply, Equiv.swap_apply_left] using (show (P.blockOf y).val < (P.blockOf x).val from hbad)
  · intro z hz
    simp only [swapped, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hz.ne (hz.trans hxy).ne]

end ResidueShelling
end

-- ResidueMerge
section



open Finset Rossi
open Rossi.RemainderOne

namespace ResidueShelling

abbrev singletonQuotient {n d r : ℕ} (P : Part n d r) :
    Rossi.RemainderOne.Partition (period d r) P.blockCount :=
  ⟨discreteRossi P.blockCount_pos, discreteRossi_valid P.blockCount_pos⟩

noncomputable def window {n d r : ℕ} (P : Part n d r) (hrd : r < d)
    (i : ℕ) (hw : i + period d r < P.blockCount) : Part n d r :=
  upperInverse P hrd
    (merge (singletonQuotient P) i (period d r) (by change _ ≤ P.blockCount - 1; omega)
      (dvd_refl _))

theorem window_le {n d r : ℕ} (P : Part n d r) (hrd : r < d)
    (i : ℕ) (hw : i + period d r < P.blockCount) : P ≤ window P hrd i hw :=
  upperInverse_le hrd _ ((discreteRossi_le_iff _ _).mp (le_merge _ _ _ _ _))

theorem window_cover {n d r : ℕ} (P : Part n d r) (hr : 0 < r) (hrd : r < d)
    (i : ℕ) (hw : i + period d r < P.blockCount) : P ⋖ window P hrd i hw := by
  let S := singletonQuotient P
  let h₁ : i + period d r ≤ S.val.separators := by change _ ≤ P.blockCount - 1; omega
  let q := merge S i (period d r) h₁ (dvd_refl _)
  let e := upperEquiv P hrd
  have hc : (⟨S, show S ≤ S from le_rfl⟩ : Set.Ici S) ⋖ ⟨q, le_merge _ _ _ _ _⟩ := by
    refine ⟨(covBy_merge _ (by have := period_gt_one hr hrd; omega) _ h₁).lt, ?_⟩
    intro b hb hq
    exact (covBy_merge _ (by have := period_gt_one hr hrd; omega) _ h₁).2 hb hq
  have hh := (apply_covBy_apply_iff e.symm).mpr hc
  have he : e.symm (⟨S, show S ≤ S from le_rfl⟩ : Set.Ici S) = (⊥ : Set.Ici P) := e.symm.map_bot
  rw [he] at hh
  refine ⟨hh.lt, fun {a} ha hq => ?_⟩
  exact hh.2 (c := ⟨a, ha.le⟩) ha hq

theorem window_count {n d r : ℕ} (P : Part n d r) (hrd : r < d)
    (i : ℕ) (hw : i + period d r < P.blockCount) :
    (window P hrd i hw).blockCount = P.blockCount - period d r := by
  change P.blockCount - 1 - period d r + 1 = P.blockCount - period d r
  omega

theorem window_to_native {n d r : ℕ} {P Q : Part n d r} (hrd : r < d)
    (i : ℕ) (hw : i + period d r < P.blockCount) (hpq : P ≤ Q)
    {f : Fin P.blockCount → Fin Q.blockCount} (hf : ∀ x, f (P.blockOf x) = Q.blockOf x)
    (h : ∀ a b : Fin P.blockCount, i ≤ a.val → a.val ≤ i+period d r →
      i ≤ b.val → b.val ≤ i+period d r → f a = f b) : window P hrd i hw ≤ Q := by
  let S := singletonQuotient P
  let h₁ : i + period d r ≤ S.val.separators := by change _ ≤ P.blockCount-1; omega
  let M := merge S i (period d r) h₁ (dvd_refl _)
  let D := upperMap P hrd ⟨Q,hpq⟩
  let e := upperEquiv P hrd
  let g : Fin (S.val.separators+1) → Fin (D.val.separators+1) :=
    fun a => (f (a.cast (Nat.sub_add_cancel P.blockCount_pos))).cast (upperMap_count hrd ⟨Q,hpq⟩).symm
  have hg (a : Fin P.blockCount) : g (S.val.blockOf a) = D.val.blockOf a := by
    apply Fin.ext
    obtain ⟨x, rfl⟩ := P.onto a
    change (f (P.blockOf x)).val = (D.val.blockOf (P.blockOf x)).val
    rw [hf]
    exact (upperMap_eval hrd ⟨Q,hpq⟩ x).symm
  have hM : M ≤ D := (merge_le_iff h₁ _ ((discreteRossi_le_iff _ _).mpr
      (upperMap_monotone hrd ⟨Q,hpq⟩)) hg).mpr (fun a b ha ha' hb hb' => by
    apply Fin.ext
    change (f (a.cast (Nat.sub_add_cancel P.blockCount_pos))).val =
      (f (b.cast (Nat.sub_add_cancel P.blockCount_pos))).val
    exact congrArg Fin.val (h (a.cast _) (b.cast _) ha ha' hb hb'))
  have hh := e.symm.monotone (show (⟨M, le_merge _ _ _ _ _⟩ : Set.Ici S) ≤ e ⟨Q,hpq⟩ from hM)
  rw [e.symm_apply_apply] at hh
  exact hh

end ResidueShelling
end

-- ResidueGroups
section


open Finset Function

namespace ResidueShelling

section Fibers

variable {k q : ℕ} {f : Fin k → Fin q}

theorem mem_fiber {j : Fin q} {i : Fin k} : i ∈ fiber f j ↔ f i = j := by
  simp [fiber]

theorem fiber_interval (hm : Monotone f) {a b c : Fin k}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : f a = f c) : f b = f a :=
  le_antisymm ((hm hbc).trans_eq hac.symm) (hm hab)

theorem card_Icc_fin {a b : Fin k} (_h : a ≤ b) :
    (Icc a b).card = b.val + 1 - a.val := by
  have he : (Icc a b).map ⟨Fin.val, Fin.val_injective⟩ = Icc a.val b.val := by
    ext x
    simp only [mem_map, mem_Icc, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hx.2.trans_lt b.isLt⟩, hx, rfl⟩
  rw [← card_map (f := ⟨Fin.val, Fin.val_injective⟩), he, Nat.card_Icc]


theorem exists_fiber_interval (hm : Monotone f) (hs : Surjective f) (j : Fin q) :
    ∃ a b : Fin k, a ≤ b ∧ fiber f j = Icc a b ∧
      (fiber f j).card = b.val + 1 - a.val := by
  have hn : (fiber f j).Nonempty := (hs j).imp fun _ hx => mem_fiber.mpr hx
  let a := (fiber f j).min' hn
  let b := (fiber f j).max' hn
  have ha := min'_mem _ hn
  have hb := max'_mem _ hn
  have hab := min'_le _ _ hb
  have hfa := mem_fiber.mp ha
  have hfb := mem_fiber.mp hb
  have he : fiber f j = Icc a b := by
    ext i
    rw [mem_Icc]
    constructor
    · intro hi
      exact ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    · intro hi
      exact mem_fiber.mpr ((fiber_interval hm hi.1 hi.2 (hfa.trans hfb.symm)).trans hfa)
  exact ⟨a, b, hab, he, he ▸ card_Icc_fin hab⟩

theorem covering_window {a b : Fin k} {i m : ℕ}
    (hai : a.val ≤ i) (hib : i + 1 ≤ b.val) (hm : 0 < m)
    (hwidth : a.val + m ≤ b.val) :
    ∃ t : ℕ, a.val ≤ t ∧ t ≤ i ∧ i + 1 ≤ t + m ∧ t + m ≤ b.val := by
  refine ⟨min i (b.val - m), ?_, min_le_left _ _, ?_, ?_⟩
  · exact le_min hai (by omega)
  · by_cases h : i ≤ b.val - m
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (by omega)]; omega
  · have := min_le_right i (b.val-m)
    omega

theorem card_fiber_sum (f : Fin k → Fin q) : ∑ j, (fiber f j).card = k := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Fin q))) (f := f) (fun _ _ => mem_univ _)
  simpa only [card_univ, Fintype.card_fin, fiber] using h.symm

theorem map_eq_of_card_fiber_eq {g : Fin k → Fin q}
    (hf : Monotone f) (hg : Monotone g) (he : ∀ j, (fiber f j).card = (fiber g j).card) :
    f = g := by
  classical
  have hcard (H : Fin k → Fin q) (j : Fin q) :
      (univ.filter fun a => H a ≤ j).card = ∑ s ∈ Iic j, (fiber H s).card := by
    rw [card_eq_sum_card_fiberwise (f := H) (t := Iic j)
      (by intro a ha; exact mem_Iic.mpr (mem_filter.mp ha).2)]
    apply sum_congr rfl
    intro s hs
    congr 1
    ext a
    simp only [fiber, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ mem_Iic.mp hs, h⟩⟩
  have aux (f g : Fin k → Fin q) (hf : Monotone f) (hg : Monotone g)
      (hcard : ∀ j : Fin q, (univ.filter fun a => f a ≤ j).card =
        (univ.filter fun a => g a ≤ j).card) (a : Fin k) : g a ≤ f a := by
    by_contra! hn
    let U := univ.filter (fun x => g x ≤ f a)
    let V := univ.filter (fun x => f x ≤ f a)
    have hUV : U ⊂ V := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun h => ?_⟩
      · have hgx := (mem_filter.mp hx).2
        have hxa : x ≤ a := by
          by_contra! hh
          exact (hn.trans_le (hg hh.le)).not_ge hgx
        exact mem_filter.mpr ⟨mem_univ _, hf hxa⟩
      · have hv : a ∈ V := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
        rw [← h] at hv
        exact hn.not_ge (mem_filter.mp hv).2
    exact (card_lt_card hUV).ne (hcard (f a)).symm
  have hc (j : Fin q) : (univ.filter fun a => f a ≤ j).card =
      (univ.filter fun a => g a ≤ j).card := by
    rw [hcard, hcard]
    exact sum_congr rfl (fun j _ => he j)
  exact funext fun a => le_antisymm (aux g f hg hf (fun j => (hc j).symm) a) (aux f g hf hg hc a)

end Fibers

theorem count_max_of_residual_lt {d r a b J K : ℕ} (hd : 0 < d)
    (h : a ≡ b [MOD period d r])
    (hw : r * a + d * K = r * b + d * J) (hj : J < stepExcess d r) : a ≤ b := by
  by_contra! hab
  have hm : period d r ∣ a - b := (Nat.modEq_iff_dvd' hab.le).mp h.symm
  have hmin : period d r ≤ a - b := Nat.le_of_dvd (by omega) hm
  have hm' : b + period d r ≤ a := by omega
  have hr := Nat.mul_le_mul_left r hm'
  rw [mul_add, mul_comm r (period d r), period_mul_residue] at hr
  have hlt := Nat.mul_lt_mul_of_pos_left hj hd
  omega

end ResidueShelling
end

-- ResidueWindow
section




open Finset Function Rossi

namespace ResidueShelling

variable {n d r : ℕ}

def windowIndices (P : Part n d r) (i : ℕ) : Finset (Fin P.blockCount) :=
  univ.filter fun j => i ≤ j.val ∧ j.val ≤ i + period d r

theorem mem_windowIndices {P : Part n d r} {i : ℕ} {j : Fin P.blockCount} :
    j ∈ windowIndices P i ↔ i ≤ j.val ∧ j.val ≤ i + period d r := by
  simp [windowIndices]

def windowIndex (P : Part n d r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) : Fin (window P hrd i hw).blockCount :=
  ⟨i, by rw [window_count]; omega⟩

private theorem window_eval (P : Part n d r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) (x : Fin n) :
    ((window P hrd i hw).blockOf x).val =
      if (P.blockOf x).val ≤ i then (P.blockOf x).val
      else if (P.blockOf x).val ≤ i + period d r then i
      else (P.blockOf x).val - period d r := rfl

theorem window_block (P : Part n d r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) :
    block (window P hrd i hw) (windowIndex P hrd i hw) =
      (windowIndices P i).biUnion (block P) := by
  ext x
  rw [mem_block, ← Fin.val_inj, window_eval, mem_biUnion]
  change (if (P.blockOf x).val ≤ i then (P.blockOf x).val
    else if (P.blockOf x).val ≤ i + period d r then i
    else (P.blockOf x).val - period d r) = i ↔ _
  have he : (∃ j ∈ windowIndices P i, x ∈ block P j) ↔ P.blockOf x ∈ windowIndices P i := by
    constructor
    · rintro ⟨j, hj, hx⟩
      rwa [(mem_block _ _ _).mp hx]
    · exact fun h => ⟨_, h, (mem_block _ _ _).mpr rfl⟩
  rw [he, mem_windowIndices]
  by_cases h₁ : (P.blockOf x).val ≤ i
  · simp only [ite_eq_left h₁]
    omega
  by_cases h₂ : (P.blockOf x).val ≤ i + period d r
  · rw [ite_eq_right h₁, ite_eq_left h₂]
    omega
  · rw [ite_eq_right h₁, ite_eq_right h₂]
    omega

theorem window_block_before (P : Part n d r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) (a : Fin (window P hrd i hw).blockCount)
    (ha : a.val < i) :
    block (window P hrd i hw) a = block P ⟨a.val, by omega⟩ := by
  ext x
  rw [mem_block, mem_block, ← Fin.val_inj, ← Fin.val_inj, window_eval]
  change (if (P.blockOf x).val ≤ i then (P.blockOf x).val
    else if (P.blockOf x).val ≤ i + period d r then i
    else (P.blockOf x).val - period d r) = a.val ↔ (P.blockOf x).val = a.val
  by_cases h₁ : (P.blockOf x).val ≤ i
  · simp only [ite_eq_left h₁]
  by_cases h₂ : (P.blockOf x).val ≤ i + period d r
  · rw [ite_eq_right h₁, ite_eq_left h₂]
    omega
  · rw [ite_eq_right h₁, ite_eq_right h₂]
    omega

theorem window_size (P : Part n d r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) :
    (block (window P hrd i hw) (windowIndex P hrd i hw)).card =
      (period d r + 1) * r + d * ∑ j ∈ windowIndices P i, excess P j := by
  have he : windowIndices P i =
      Icc (⟨i, by omega⟩ : Fin P.blockCount) ⟨i + period d r, hw⟩ := by
    ext j
    rw [mem_windowIndices, Finset.mem_Icc]
    rfl
  have hc : (windowIndices P i).card = period d r + 1 := by
    rw [he, card_Icc_fin (by change i ≤ i + period d r; omega)]
    change i + period d r + 1 - i = _
    omega
  rw [window_block, card_biUnion fun _ _ _ _ hn => fiber_disjoint hn]
  simp_rw [card_block P, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc]
  rfl

theorem window_eq_of_indices {P : Part n d r} (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount) (x y : Fin n)
    (hx : P.blockOf x ∈ windowIndices P i) (hy : P.blockOf y ∈ windowIndices P i) :
    (window P hrd i hw).blockOf x = (window P hrd i hw).blockOf y :=
  ((mem_block _ _ _).mp (by
    rw [window_block]
    exact mem_biUnion.mpr ⟨_, hx, (mem_block _ _ _).mpr rfl⟩)).trans
    ((mem_block _ _ _).mp (by
      rw [window_block]
      exact mem_biUnion.mpr ⟨_, hy, (mem_block _ _ _).mpr rfl⟩)).symm

theorem window_size_improves {P : Part n d r} (hr : 0 < r) (hrd : r < d) (i : ℕ)
    (hw : i + period d r < P.blockCount)
    (hJ : excess P ⟨i, by omega⟩ < ∑ j ∈ windowIndices P i, excess P j) :
    ∃ A : Part n d r, A ≤ window P hrd i hw ∧ atomKey A < atomKey P := by
  let Z := window P hrd i hw
  let z := windowIndex P hrd i hw
  let J := ∑ j ∈ windowIndices P i, excess P j
  let t := period d r + 1
  have ht : 0 < t := Nat.succ_pos _
  let w : Fin t → ℕ := packedWeights r d J
  have hs : ∑ j, w j = (block Z z).card :=
    (packedWeights_sum ht _).trans (window_size P hrd i hw).symm
  let A := splitBlock Z z ht w hs (packedWeights_pos hr _) (packedWeights_res hrd _)
  have hc : A.blockCount = P.blockCount := by
    change (window P hrd i hw).blockCount + t - 1 = _
    rw [window_count]
    dsimp [t]
    omega
  let j : Fin n := ⟨i, (show i < P.blockCount by omega).trans_le (part_count_le P)⟩
  refine ⟨A, splitBlock_le _ _ _ _ _ _ _, atomKey_lt_of_size hc j ?_ ?_⟩
  · have hj : j.val < P.blockCount := by dsimp [j]; omega
    have hj' := hj
    rw [← hc] at hj'
    rw [sizeAt, sizeAt, dite_eq_left hj, dite_eq_left hj', card_block]
    have he : (⟨j.val, hj'⟩ : Fin A.blockCount) = splitIndex Z.blockCount z ht ⟨0,ht⟩ :=
      Fin.ext (by change i = i + 0; omega)
    rw [he]
    change r + d * excess P ⟨j.val,hj⟩ <
      (univ.filter (fun x => splitLabel Z z ht w hs x = splitIndex Z.blockCount z ht ⟨0,ht⟩)).card
    rw [splitFiber_card]
    change r + d * excess P ⟨i, _⟩ < r + (if (0 : ℕ) = 0 then d * J else 0)
    rw [ite_eq_left rfl]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hJ (by omega)) r
  · intro k hk
    have hki : k.val < i := hk
    have hkP : k.val < P.blockCount := by omega
    have hkA := hkP
    rw [← hc] at hkA
    have hz : k.val < Z.blockCount := hki.trans z.isLt
    let a : Fin Z.blockCount := ⟨k.val,hz⟩
    have ha : a ≠ z := fun he => hki.ne (congrArg Fin.val he)
    have he : (⟨k.val,hkA⟩ : Fin A.blockCount) = keepIndex Z.blockCount z ht a :=
      Fin.ext (by change k.val = (if k.val < i then _ else _); rw [ite_eq_left hki])
    rw [sizeAt, sizeAt, dite_eq_left hkA, dite_eq_left hkP, he]
    change (univ.filter (fun x => splitLabel Z z ht w hs x = keepIndex Z.blockCount z ht a)).card = _
    rw [keepFiber _ _ _ _ _ _ ha, window_block_before P hrd i hw a hki]

end ResidueShelling
end

-- ResidueBridge
section


open Finset

namespace ResidueShelling

section Transport

variable {α β : Type*} [PartialOrder α] [BoundedOrder α] [Fintype α] [DecidableEq α]
  [PartialOrder β] [Fintype β] [DecidableEq β]

private def projected (e : β ↪o α) (F : Finset α) : Finset β :=
  univ.filter fun x => e x ∈ F

omit [BoundedOrder α] [Fintype α] [DecidableEq β] in
private theorem mem_projected (e : β ↪o α) (F : Finset α) (x : β) :
    x ∈ projected e F ↔ e x ∈ F := by simp [projected]

private noncomputable def outside (e : β ↪o α) : Finset α := by
  classical
  exact univ.filter fun x => ⊥ < x ∧ x < ⊤ ∧ x ∉ Set.range e

omit [DecidableEq β] in
private theorem mem_outside (e : β ↪o α) (x : α) :
    x ∈ outside e ↔ ⊥ < x ∧ x < ⊤ ∧ x ∉ Set.range e := by simp [outside]

private noncomputable def extended (e : β ↪o α) (F : Finset β) : Finset α :=
  F.map e.toEmbedding ∪ outside e

omit [DecidableEq β] in
private theorem extended_projected (e : β ↪o α) (F : Finset α) (hF : properFace F)
    (ho : outside e ⊆ F) : extended e (projected e F) = F := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp h
      exact (mem_projected e F y).mp hy
    · exact ho h
  · intro hx
    by_cases h : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := h
      exact mem_union_left _ (mem_map.mpr ⟨y, (mem_projected e F y).mpr hx, rfl⟩)
    · exact mem_union_right _ ((mem_outside e x).mpr ⟨(hF.2 x hx).1, (hF.2 x hx).2, h⟩)

omit [DecidableEq β] in
private theorem projected_extends (e : β ↪o α) (F : Finset β) :
    projected e (extended e F) = F := by
  ext x
  rw [mem_projected, extended, mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨y, hy, he⟩ := mem_map.mp h
      exact e.injective he ▸ hy
    · exact ((mem_outside e (e x)).mp h).2.2 ⟨x, rfl⟩ |>.elim
  · intro h
    exact Or.inl (mem_map.mpr ⟨x, h, rfl⟩)

omit [Fintype α] [DecidableEq β] in
private theorem chain_projected (e : β ↪o α) {F : Finset α}
    (hF : properFace F) : IsChain (· ≤ ·) (projected e F : Set β) := by
  intro x hx y hy hne
  exact (hF.1 ((mem_projected e F x).mp hx) ((mem_projected e F y).mp hy)
    (fun he => hne (e.injective he))).imp
      (fun h => e.le_iff_le.mp h) (fun h => e.le_iff_le.mp h)

omit [DecidableEq β] in
private theorem face_extended (e : β ↪o α)
    (he : ∀ x, ⊥ < e x ∧ e x < ⊤)
    (hc : ∀ x ∈ outside e, ∀ y : α, ⊥ < y → y < ⊤ → x ≤ y ∨ y ≤ x)
    {F : Finset β} (hF : IsChain (· ≤ ·) (F : Set β)) : properFace (extended e F) := by
  have hproper (x : α) (hx : x ∈ extended e F) : ⊥ < x ∧ x < ⊤ := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact he u
    · exact ⟨((mem_outside e x).mp hx).1, ((mem_outside e x).mp hx).2.1⟩
  refine ⟨?_, hproper⟩
  intro x hx y hy hn
  rcases mem_union.mp hx with hx' | hx'
  · rcases mem_union.mp hy with hy' | hy'
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx'
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy'
      exact (hF hu hv (fun h => hn (congrArg e h))).imp
        (fun h => e.monotone h) (fun h => e.monotone h)
    · exact (hc y hy' x (hproper x hx).1 (hproper x hx).2).symm
  · exact hc x hx' y (hproper y hy).1 (hproper y hy).2

omit [DecidableEq β] in
private theorem outside_of_max {F : Finset α} (e : β ↪o α)
    (hc : ∀ x ∈ outside e, ∀ y : α, ⊥ < y → y < ⊤ → x ≤ y ∨ y ≤ x)
    (hF : Maximal properFace F) : outside e ⊆ F := by
  intro x hx
  have hx' := (mem_outside e x).mp hx
  have hc' (y : α) (hy : y ∈ F) (_hne : x ≠ y) : x ≤ y ∨ y ≤ x :=
    hc x hx y (hF.1.2 y hy).1 (hF.1.2 y hy).2
  have hface : properFace (insert x F) := by
    refine ⟨by simpa only [coe_insert] using hF.1.1.insert hc', ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hx'.1, hx'.2.1⟩
    · exact hF.1.2 z hz
  exact hF.2 hface (subset_insert x F) (mem_insert_self _ _)

omit [BoundedOrder α] [Fintype α] [DecidableEq β] in
private theorem projected_subset (e : β ↪o α) {F G : Finset α} (h : F ⊆ G) :
    projected e F ⊆ projected e G :=
  fun _ hx => (mem_projected _ _ _).mpr (h ((mem_projected _ _ _).mp hx))

omit [DecidableEq β] in
private theorem extended_subset (e : β ↪o α) {F G : Finset β} (h : F ⊆ G) :
    extended e F ⊆ extended e G :=
  union_subset_union (map_subset_map.mpr h) Subset.rfl

private noncomputable def transportedFacets (e : β ↪o α)
    (he : ∀ x, ⊥ < e x ∧ e x < ⊤)
    (hc : ∀ x ∈ outside e, ∀ y : α, ⊥ < y → y < ⊤ → x ≤ y ∨ y ≤ x) :
    {F : Finset α // Maximal properFace F} ≃
    {F : Finset β // Maximal (fun F : Finset β => IsChain (· ≤ ·) (F : Set β)) F} where
  toFun F :=
    ⟨projected e F.val, chain_projected e F.property.1, fun {G} hG hFG => by
      have hsub : F.val ⊆ extended e G := by
        rw [← extended_projected e F.val F.property.1 (outside_of_max e hc F.property)]
        exact extended_subset e hFG
      have hmax := projected_subset e (F.property.2 (face_extended e he hc hG) hsub)
      rwa [projected_extends] at hmax⟩
  invFun G :=
    ⟨extended e G.val, face_extended e he hc G.property.1, fun {F} hF hGF => by
      have hsub : G.val ⊆ projected e F := by
        have hm := projected_subset e hGF
        rwa [projected_extends] at hm
      have hs := G.property.2 (chain_projected e hF) hsub
      intro x hx
      by_cases him : x ∈ Set.range e
      · obtain ⟨y, rfl⟩ := him
        exact mem_union_left _ (mem_map.mpr ⟨y, hs ((mem_projected e F y).mpr hx), rfl⟩)
      · exact mem_union_right _ ((mem_outside e x).mpr ⟨(hF.2 x hx).1, (hF.2 x hx).2, him⟩)⟩
  left_inv F := Subtype.ext (extended_projected e _ F.property.1 (outside_of_max e hc F.property))
  right_inv G := Subtype.ext (projected_extends e _)

theorem transportShelling (e : β ↪o α) (he : ∀ x, ⊥ < e x ∧ e x < ⊤)
    (hc : ∀ x ∈ outside e, ∀ y : α, ⊥ < y → y < ⊤ → x ≤ y ∨ y ≤ x)
    (order : RecursiveAtomShelling.CoverOrder α)
    (rao : RecursiveAtomShelling.IsRAOFrom order [] (⊥ : α)) :
    ∃ m : ℕ, ∃ F : Fin m → Finset β, Function.Injective F ∧
      (∀ A, Maximal (fun T : Finset β => IsChain (· ≤ ·) (T : Set β)) A ↔ ∃ i : Fin m, F i = A) ∧
      ∀ i j : Fin m, i < j →
        ∃ k, ∃ v ∈ F j, k < j ∧ (F i ∩ F j) ⊆ (F k ∩ F j) ∧ F k ∩ F j = (F j).erase v := by
  obtain ⟨m, f, hf⟩ := nonpureShellingOfRAO order rao
  let G := f.trans (transportedFacets e he hc)
  let F := fun i => (G i).val
  refine ⟨m, F, fun _ _ h => G.injective (Subtype.ext h), ?_, ?_⟩
  · intro A
    constructor
    · intro h
      obtain ⟨i, hi⟩ := G.surjective ⟨A,h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (G i).property
  · intro i j hij
    obtain ⟨k, hk, x, hx, hd⟩ := hf hij
    have hnot : x ∉ outside e := fun h => (mem_sdiff.mp hx).2 (outside_of_max e hc (f i).property h)
    have hx' := (f j).property.1.2 x (mem_sdiff.mp hx).1
    obtain ⟨v, rfl⟩ : ∃ v, e v = x := by
      by_contra hn
      exact hnot ((mem_outside e _).mpr ⟨hx'.1, hx'.2, hn⟩)
    have hmem (a : Fin m) (z : β) : z ∈ F a ↔ e z ∈ (f a).val := mem_projected e _ _
    refine ⟨k, v, (hmem _ _).mpr (mem_sdiff.mp hx).1, hk, ?_, ?_⟩
    · intro z hz
      have hz' := mem_inter.mp hz
      refine mem_inter.mpr ⟨(hmem _ _).mpr ?_, hz'.2⟩
      by_contra h
      have hh : e z ∈ (f j).val \ (f k).val := mem_sdiff.mpr ⟨(hmem _ _).mp hz'.2, h⟩
      rw [hd] at hh
      exact (mem_sdiff.mp hx).2 (mem_singleton.mp hh ▸ (hmem _ _).mp hz'.1)
    · ext z
      simp only [mem_inter, mem_erase, hmem]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        refine ⟨fun he => ?_, hz₂⟩
        subst z
        exact (mem_sdiff.mp (by simp [hd] : e v ∈ (f j).val \ (f k).val)).2 hz₁
      · rintro ⟨hz₁, hz₂⟩
        refine ⟨by_contra fun hn => hz₁ (e.injective ?_), hz₂⟩
        exact mem_singleton.mp (hd ▸ mem_sdiff.mpr ⟨hz₂, hn⟩)

end Transport
end ResidueShelling

namespace ResidueShelling

theorem part_le_one {n d r : ℕ} (P Q : Part n d r)
    (hq : Q.blockCount = 1) : P ≤ Q := by
  let z : Fin Q.blockCount := ⟨0, Q.blockCount_pos⟩
  have he (j : Fin Q.blockCount) : z = j := by
    apply Fin.ext
    have := j.isLt
    change 0 = j.val
    omega
  exact ⟨fun _ => z, fun _ _ _ => le_rfl, fun j => ⟨⟨0,P.blockCount_pos⟩, he j⟩,
    fun x => he (Q.blockOf x)⟩

def properEmbedding {n d r : ℕ} : Proper n d r ↪o Completed n d r where
  toFun P := (P.val : Completed n d r)
  inj' := fun _ _ h => Subtype.ext (WithTop.coe_injective (WithBot.coe_injective h))
  map_rel_iff' := by
    intro _ _
    exact WithBot.coe_le_coe.trans WithTop.coe_le_coe

theorem chain_iff_proper {n d r : ℕ} (F : Finset (Proper n d r)) :
    saganSundaramQ67Chain F ↔ IsChain (· ≤ ·) (F : Set (Proper n d r)) := by
  constructor
  · intro h a ha b hb _
    exact h a ha b hb
  · intro h a ha b hb
    by_cases hn : a = b
    · subst b
      exact Or.inl (show a.val ≤ a.val from le_rfl)
    · exact h ha hb hn

theorem shellable_of_rao {n d r : ℕ}
    (order : RecursiveAtomShelling.CoverOrder (Completed n d r))
    (rao : RecursiveAtomShelling.IsRAOFrom order [] ⊥) : saganSundaramQ67Shellable n d r := by
  classical
  let : Fintype (Completed n d r) := Fintype.ofFinite _
  let : Fintype (Proper n d r) := Fintype.ofFinite _
  have he (P : Proper n d r) : ⊥ < properEmbedding P ∧ properEmbedding P < ⊤ :=
    ⟨WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
  have native {X : Completed n d r} (h : ⊥ < X) (ht : X < ⊤) :
      ∃ P : Part n d r, (P : Completed n d r) = X := by
    obtain ⟨W, rfl⟩ := WithBot.ne_bot_iff_exists.mp h.ne'
    exact (WithTop.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp ht).ne).imp
      (fun _ h => congrArg _ h)
  have hc (X : Completed n d r) (hX : X ∈ outside properEmbedding)
      (Y : Completed n d r) (hy : ⊥ < Y) (hty : Y < ⊤) : X ≤ Y ∨ Y ≤ X := by
    obtain ⟨hx, htx, hnot⟩ := (mem_outside properEmbedding X).mp hX
    obtain ⟨P, rfl⟩ := native hx htx
    obtain ⟨Q, rfl⟩ := native hy hty
    have hcount : P.blockCount = 1 := by
      by_contra hn
      exact hnot ⟨⟨P, by have := P.blockCount_pos; omega⟩, rfl⟩
    exact Or.inr (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (part_le_one Q P hcount)))
  obtain ⟨m, F, hi, hf, hs⟩ := transportShelling properEmbedding he hc order rao
  unfold saganSundaramQ67Shellable
  refine ⟨m, F, hi, fun A => ?_, fun i j hij => ?_⟩
  · rw [← hf]
    constructor
    · rintro ⟨ha, hmax⟩
      exact ⟨(chain_iff_proper A).mp ha, fun _ hb hs =>
        (hmax _ ((chain_iff_proper _).mpr hb) hs).subset⟩
    · rintro ⟨ha, hmax⟩
      exact ⟨(chain_iff_proper A).mpr ha, fun C hc hs =>
        Subset.antisymm (hmax ((chain_iff_proper C).mp hc) hs) hs⟩
  · obtain ⟨k, v, hv, hk, hh, h⟩ := hs i j hij
    exact ⟨k, v, hk, hv, hh, h⟩

end ResidueShelling
end

-- ResidueCanonical
section



open Finset Function

namespace ResidueShelling

variable {n d r q : ℕ} {A B : Part n d r}

def Normalized (B : Part n d r) (f : Fin B.blockCount → Fin q) : Prop :=
  (∀ j, ∑ i ∈ fiber f j, excess B i < stepExcess d r) ∧
  (∀ i a : Fin B.blockCount, a < i → f a = f i → excess B i = 0) ∧
  (∀ x y : Fin n, f (B.blockOf x) = f (B.blockOf y) →
    B.blockOf x < B.blockOf y → x < y)

theorem group_ground_eq {f : Fin A.blockCount → Fin q} {g : Fin B.blockCount → Fin q}
    (he : ∀ x, f (A.blockOf x) = g (B.blockOf x)) (j : Fin q) :
    (fiber f j).biUnion (block A) = (fiber g j).biUnion (block B) := by
  have hg (P : Part n d r) (H : Fin P.blockCount → Fin q) (x : Fin n) :
      x ∈ (fiber H j).biUnion (block P) ↔ H (P.blockOf x) = j := by
    simp only [mem_biUnion, mem_fiber, mem_block]
    exact ⟨fun ⟨i, hi, hx⟩ => hx.symm ▸ hi, fun h => ⟨_, h, rfl⟩⟩
  ext x
  rw [hg, hg, he]

theorem normalized_first (hd : 0 < d) {f : Fin A.blockCount → Fin q}
    {g : Fin B.blockCount → Fin q} (hf : Monotone f) (hg : Monotone g)
    (he : ∀ x, f (A.blockOf x) = g (B.blockOf x))
    (hm : ∀ j, (fiber f j).card ≡ (fiber g j).card [MOD period d r])
    (hB : Normalized B g) : ¬ atomKey A < atomKey B := by
  classical
  have hsum (j : Fin q) :
      r * (fiber f j).card + d * ∑ i ∈ fiber f j, excess A i =
      r * (fiber g j).card + d * ∑ i ∈ fiber g j, excess B i := by
    rw [← card_fiber_group, ← card_fiber_group, group_ground_eq he]
  have hcard (j : Fin q) : (fiber f j).card ≤ (fiber g j).card :=
    count_max_of_residual_lt hd (hm j) (hsum j) (hB.1 j)
  have hcount : A.blockCount ≤ B.blockCount := by
    rw [← card_fiber_sum f, ← card_fiber_sum g]
    exact sum_le_sum fun j _ => hcard j
  intro h
  have h' := Prod.Lex.toLex_lt_toLex.mp h
  have hrest := h'.resolve_left (fun hr => hr.not_ge hcount)
  have hc : A.blockCount = B.blockCount := hrest.1
  have hcardEq (j : Fin q) : (fiber f j).card = (fiber g j).card := by
    by_contra! hn
    have hlt := sum_lt_sum (fun i _ => hcard i) ⟨j, mem_univ _, lt_of_le_of_ne (hcard j) hn⟩
    rw [card_fiber_sum, card_fiber_sum, hc] at hlt
    exact (lt_irrefl _ hlt)
  let e : Fin B.blockCount ≃ Fin A.blockCount := finCongr hc.symm
  have he_mono : Monotone e := fun _ _ h => h
  have hfiber (j : Fin q) : (fiber (f ∘ e) j).map e.toEmbedding = fiber f j := by
    ext a
    simp only [mem_map, mem_fiber, e.toEmbedding_apply, comp_apply]
    exact ⟨fun ⟨i, hi, hia⟩ => hia ▸ hi, fun ha => ⟨e.symm a, by simpa using ha, e.apply_symm_apply a⟩⟩
  have hfg : f ∘ e = g :=
    map_eq_of_card_fiber_eq (hf.comp he_mono) hg
      (fun j => by rw [← card_map (f := e.toEmbedding), hfiber, hcardEq])
  let E (i : Fin B.blockCount) := excess A (e i)
  have hE (i : Fin B.blockCount) : (block A (e i)).card = r + d * E i := card_block _ _
  have hsumE (j : Fin q) : ∑ i ∈ fiber g j, E i = ∑ i ∈ fiber g j, excess B i := by
    have hs := hsum j
    rw [hcardEq, add_right_inj, Nat.mul_left_cancel_iff hd] at hs
    calc
      ∑ i ∈ fiber g j, E i = ∑ i ∈ fiber (f ∘ e) j, E i := by rw [hfg]
      _ = ∑ i ∈ (fiber (f ∘ e) j).map e.toEmbedding, excess A i := (Finset.sum_map (fiber (f ∘ e) j) e.toEmbedding (fun i => excess A i)).symm
      _ = ∑ i ∈ fiber g j, excess B i := by rwa [hfiber]
  have E_compare {i : Fin B.blockCount} (hpre : ∀ j : Fin B.blockCount, j < i → E j = excess B j) :
      E i ≤ excess B i := by
    by_contra! hbad
    have hpoint (j : Fin B.blockCount) (hj : j ∈ fiber g (g i)) : excess B j ≤ E j := by
      rcases lt_trichotomy j i with hj' | rfl | hij
      · rw [hpre j hj']
      · exact hbad.le
      · rw [hB.2.1 j i hij (mem_fiber.mp hj).symm]
        exact Nat.zero_le _
    exact (sum_lt_sum hpoint ⟨i, mem_fiber.mpr rfl, hbad⟩).ne (hsumE (g i)).symm
  have hsize (i : Fin n) (hi : i.val < B.blockCount) :
      sizeAt A i = r + d * E ⟨i.val, hi⟩ := by
    unfold sizeAt
    rw [dite_eq_left (by omega : i.val < A.blockCount)]
    exact hE ⟨i.val,hi⟩
  have hfirst (i : Fin n) (hi : sizeAt B i < sizeAt A i)
      (hpre : ∀ j, j < i → sizeAt A j = sizeAt B j) : False := by
    by_cases hlt : i.val < B.blockCount
    · rw [hsize i hlt, sizeAt, dite_eq_left hlt, card_block] at hi
      have hc' := E_compare (i := ⟨i.val,hlt⟩) (fun j hj => by
        let k : Fin n := ⟨j.val, j.isLt.trans_le (part_count_le B)⟩
        have hk := hpre k hj
        rw [hsize k j.isLt, sizeAt, dite_eq_left j.isLt, card_block, add_right_inj] at hk
        exact Nat.eq_of_mul_eq_mul_left hd hk)
      exact hi.not_ge (Nat.add_le_add_left (Nat.mul_le_mul_left d hc') r)
    · have hlt' : ¬ i.val < A.blockCount := by omega
      simp only [sizeAt, dite_eq_right hlt, dite_eq_right hlt', lt_irrefl] at hi
  have hlast (hs : ∀ i, sizeAt A i = sizeAt B i) (x : Fin n)
      (hx : (A.blockOf x).val < (B.blockOf x).val)
      (hpre : ∀ y, y < x → (A.blockOf y).val = (B.blockOf y).val) : False := by
    let i := e.symm (A.blockOf x)
    have hix : i < B.blockOf x := hx
    have hfgi : g i = g (B.blockOf x) := by
      rw [← congrFun hfg i, comp_apply, e.apply_symm_apply]
      exact he x
    have hCard : (block A (e i)).card = (block B i).card := by
      let z : Fin n := ⟨i.val,i.isLt.trans_le (part_count_le B)⟩
      have hz := hs z
      have hzB : z.val < B.blockCount := i.isLt
      have hzA : z.val < A.blockCount := by omega
      rw [sizeAt, sizeAt, dite_eq_left hzA, dite_eq_left hzB] at hz
      exact hz
    have hsubset : block B i ⊆ block A (e i) := by
      intro y hy
      have hby := (mem_block _ _ _).mp hy
      have hyx : y < x := hB.2.2 y x (hby ▸ hfgi) (hby ▸ hix)
      exact (mem_block _ _ _).mpr (Fin.ext ((hpre y hyx).trans (congrArg Fin.val hby)))
    have heq := eq_of_subset_of_card_le hsubset hCard.le
    have hh : x ∈ block A (e i) := (mem_block _ _ _).mpr (e.apply_symm_apply (A.blockOf x)).symm
    rw [← heq] at hh
    exact hix.ne ((mem_block _ _ _).mp hh).symm
  rcases Prod.Lex.toLex_lt_toLex.mp hrest.2 with hsize | ⟨hs, hl⟩
  · obtain ⟨i, hpre, hi⟩ := hsize
    exact hfirst i hi hpre
  · obtain ⟨x, hpre, hx⟩ := hl
    exact hlast (fun i => congrArg (fun a : Lex (Fin n → ℕᵒᵈ) => (ofLex a i).ofDual) hs) x hx hpre

end ResidueShelling
end

-- ResidueNormalize
section



open Finset Function

namespace ResidueShelling

variable {n d r q : ℕ}

def ConstantWindow {B : Part n d r} (f : Fin B.blockCount → Fin q) (i : ℕ) : Prop :=
  ∀ a b : Fin B.blockCount, a ∈ windowIndices B i → b ∈ windowIndices B i → f a = f b

theorem ordered_of_ordered_adjacent {B : Part n d r} {f : Fin B.blockCount → Fin q}
    (hm : Monotone f)
    (h : ∀ x y : Fin n, f (B.blockOf x) = f (B.blockOf y) →
      (B.blockOf x).val + 1 = (B.blockOf y).val → x < y)
    (x y : Fin n) (hxy : f (B.blockOf x) = f (B.blockOf y)) (hlt : B.blockOf x < B.blockOf y) :
    x < y := by
  generalize he : (B.blockOf y).val - (B.blockOf x).val = l
  induction l using Nat.strong_induction_on generalizing x y with
  | h l ih =>
    have hlt' : (B.blockOf x).val < (B.blockOf y).val := hlt
    by_cases hadj : (B.blockOf x).val + 1 = (B.blockOf y).val
    · exact h x y hxy hadj
    · let a : Fin B.blockCount := ⟨(B.blockOf x).val + 1, by have := (B.blockOf y).isLt; omega⟩
      obtain ⟨z,hza⟩ := B.onto a
      have hxa : B.blockOf x ≤ a := Nat.le_succ _
      have hay : a < B.blockOf y := by change (B.blockOf x).val+1 < _; omega
      have hfa := fiber_interval hm hxa hay.le hxy
      have hxz : x < z := h x z (hza ▸ hfa.symm) (by rw [hza])
      have hzy : z < y := by
        apply ih ((B.blockOf y).val - (B.blockOf z).val)
        · rw [hza]
          change (B.blockOf y).val - ((B.blockOf x).val+1) < l
          omega
        · rw [hza, hfa, hxy]
        · rwa [hza]
        · rfl
      exact hxz.trans hzy

theorem normalized_of_no_window {B : Part n d r} (hr : 0 < r) (hrd : r < d)
    (hB : (⊥ : Completed n d r) ⋖ (B : Completed n d r))
    {f : Fin B.blockCount → Fin q} (hm : Monotone f) (hs : Surjective f)
    (hlarge : ∀ j, (fiber f j).card = 1 ∨ period d r + 1 ≤ (fiber f j).card)
    (hn : ∀ i (hi : i + period d r < B.blockCount), ConstantWindow f i →
      ∀ T : Part n d r, T ≤ window B hrd i hi → ¬ atomKey T < atomKey B) :
    Normalized B f := by
  classical
  have hinterval (j : Fin q) := exists_fiber_interval hm hs j
  have hlocal {j : Fin q} {a b : Fin B.blockCount}
      (he : fiber f j = Finset.Icc a b) (hw : a.val + period d r ≤ b.val)
      {i : ℕ} (hai : a.val ≤ i) (hib : i + 1 ≤ b.val) :
      ∃ (t : ℕ) (_ht : t + period d r < B.blockCount), t ≤ i ∧ i+1 ≤ t+period d r ∧ ConstantWindow f t := by
    obtain ⟨t, ht₁, ht₂, ht₃, ht₄⟩ := covering_window hai hib
      (by have := period_gt_one hr hrd; omega : 0 < period d r) hw
    refine ⟨t, ht₄.trans_lt b.isLt, ht₂, ht₃, fun v w hv hw => ?_⟩
    have hmem (u : Fin B.blockCount) (hu : u ∈ windowIndices B t) : u ∈ fiber f j := by
      rw [he, Finset.mem_Icc]
      have hu' := mem_windowIndices.mp hu
      exact ⟨ht₁.trans hu'.1, hu'.2.trans ht₄⟩
    exact (mem_fiber.mp (hmem v hv)).trans (mem_fiber.mp (hmem w hw)).symm
  have hzero (i c : Fin B.blockCount) (hci : c < i) (hfci : f c = f i) : excess B i = 0 := by
    obtain ⟨a, b, hab, he, hc⟩ := hinterval (f i)
    have hmem (j : Fin B.blockCount) (hj : f j = f i) : a ≤ j ∧ j ≤ b := by
      have h' := mem_fiber.mpr hj
      rwa [he, Finset.mem_Icc] at h'
    have hai : a.val + 1 ≤ i.val := by
      have hac : a.val ≤ c.val := (hmem c hfci).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hac hci)
    have hib : i.val ≤ b.val := (hmem i rfl).2
    have hab' : a.val + period d r ≤ b.val := by
      rcases hlarge (f i) with h | h <;> omega
    obtain ⟨t, ht, ht₁, ht₂, hconst⟩ := hlocal he hab' (i := i.val-1) (by omega) (by omega)
    by_contra hpos
    let z : Fin B.blockCount := ⟨t, by omega⟩
    have hz : z ∈ windowIndices B t := mem_windowIndices.mpr ⟨le_rfl, Nat.le_add_right _ _⟩
    have hi : i ∈ windowIndices B t := mem_windowIndices.mpr ⟨by omega, by omega⟩
    have hne : z ≠ i := fun h => (show t ≠ i.val by omega) (congrArg Fin.val h)
    have hle := sum_le_sum_of_subset_of_nonneg
      (s := {z,i}) (t := windowIndices B t)
      (f := excess B) (fun j hj => by
        rcases mem_insert.mp hj with h | h
        · exact h.symm ▸ hz
        · exact (mem_singleton.mp h).symm ▸ hi) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hne] at hle
    have hj : excess B z < ∑ j ∈ windowIndices B t, excess B j := by omega
    obtain ⟨T, hT, hkey⟩ := window_size_improves hr hrd t ht hj
    exact hn t ht hconst T hT hkey
  refine ⟨?_, hzero, ordered_of_ordered_adjacent hm ?_⟩
  · intro j
    obtain ⟨a, b, hab, he, _⟩ := hinterval j
    have haj : a ∈ fiber f j := by
      rw [he]
      exact Finset.mem_Icc.mpr ⟨le_rfl,hab⟩
    rw [sum_eq_single a (fun i hi hn => ?_) (fun hn => (hn haj).elim)]
    · exact atom_excess_lt hr hrd hB a
    · have hfa := mem_fiber.mp haj
      have hfi := mem_fiber.mp hi
      rw [he, Finset.mem_Icc] at hi
      exact hzero i a (lt_of_le_of_ne hi.1 hn.symm) (hfa.trans hfi.symm)
  · intro x y hxy hadj
    by_contra! hbad
    have hyx : y < x := lt_of_le_of_ne hbad (fun h => by rw [h] at hadj; omega)
    let j := f (B.blockOf y)
    obtain ⟨a,b,hab,he,hc⟩ := hinterval j
    have hmem (u : Fin B.blockCount) (hu : f u = j) : a ≤ u ∧ u ≤ b := by
      have h' := mem_fiber.mpr hu
      rwa [he, Finset.mem_Icc] at h'
    have ha : a.val ≤ (B.blockOf x).val := (hmem _ hxy).1
    have hb : (B.blockOf y).val ≤ b.val := (hmem _ rfl).2
    have hw : a.val + period d r ≤ b.val := by
      rcases hlarge j with h | h <;> omega
    obtain ⟨t,ht,ht₁,ht₂,hm'⟩ := hlocal he hw ha (by omega)
    have hx : B.blockOf x ∈ windowIndices B t := mem_windowIndices.mpr ⟨ht₁, by omega⟩
    have hy : B.blockOf y ∈ windowIndices B t := mem_windowIndices.mpr ⟨by omega, by omega⟩
    have hlt : B.blockOf x < B.blockOf y := by change (B.blockOf x).val < (B.blockOf y).val; omega
    have heq := window_eq_of_indices hrd t ht y x hy hx
    exact hn t ht hm' (swapped B y x) (swapped_refines (window_le B hrd t ht) y x heq)
      (swap_key_decreases B hyx hlt)

end ResidueShelling
end

-- ResidueProof
section



open Finset Function AtomOrdering

namespace ResidueShelling

variable {n d r q : ℕ}

abbrev BottomAtoms (n d r : ℕ) := Atoms (⊥ : Completed n d r)

def completedKey (e : Completed n d r) :
    WithTop (ℕᵒᵈ ×ₗ (Lex (Fin n → ℕᵒᵈ) ×ₗ Lex (Fin n → ℕ))) :=
  match e with
  | ⊥ => ⊤
  | ((⊤ : WithTop (Part n d r)) : Completed n d r) => ⊤
  | ((P : Part n d r) : Completed n d r) => atomKey P

theorem native_of_between {X : Completed n d r} (h : ⊥ < X) (ht : X < ⊤) :
    ∃ P : Part n d r, (P : Completed n d r) = X := by
  obtain ⟨W, rfl⟩ := WithBot.ne_bot_iff_exists.mp h.ne'
  exact (WithTop.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp ht).ne).imp
    (fun _ h => congrArg _ h)

theorem completedKey_atom_injective :
    Injective (fun x : BottomAtoms n d r => completedKey x.val) := by
  intro x y h
  by_cases hx : x.val = ⊤
  · by_cases hy : y.val = ⊤
    · exact Subtype.ext (hx.trans hy.symm)
    · obtain ⟨Q,hQ⟩ := native_of_between y.property.lt (lt_of_le_of_ne le_top hy)
      change completedKey x.val = completedKey y.val at h
      rw [hx, ← hQ] at h
      exact (WithTop.coe_ne_top h.symm).elim
  · obtain ⟨P,hP⟩ := native_of_between x.property.lt (lt_of_le_of_ne le_top hx)
    by_cases hy : y.val = ⊤
    · change completedKey x.val = completedKey y.val at h
      rw [← hP,hy] at h
      exact (WithTop.coe_ne_top h).elim
    · obtain ⟨Q,hQ⟩ := native_of_between y.property.lt (lt_of_le_of_ne le_top hy)
      change completedKey x.val = completedKey y.val at h
      rw [← hP, ← hQ] at h
      have he := atomKey_injective (WithTop.coe_injective h)
      exact Subtype.ext (hP.symm.trans ((congrArg (fun P : Part n d r => (P : Completed n d r)) he).trans hQ))

noncomputable abbrev bottomOrder (n d r : ℕ) : LinearOrder (BottomAtoms n d r) :=
  LinearOrder.lift' (fun x : BottomAtoms n d r => completedKey x.val) completedKey_atom_injective

theorem key_antitone {P Q : Part n d r} (hle : P ≤ Q) : atomKey P ≤ atomKey Q := by
  rcases hle.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (atomKey_lt_of_count (count_lt_of_lt h)).le

theorem bottom_before {P Q : Part n d r} (a b : BottomAtoms n d r)
    (ha : (P : Completed n d r) = a.val) (hb : (Q : Completed n d r) = b.val) :
    Before (bottomOrder n d r) a b ↔ atomKey P < atomKey Q := by
  change completedKey a.val < completedKey b.val ↔ _
  rw [← ha, ← hb]
  exact WithTop.coe_lt_coe

private theorem native_lt_coe {A B : Part n d r} (h : A < B) :
    (A : Completed n d r) < (B : Completed n d r) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)

private theorem native_le_coe {A B : Part n d r} (h : A ≤ B) :
    (A : Completed n d r) ≤ (B : Completed n d r) :=
  WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)

theorem find_earlier_cover {A B : Part n d r} (hr : 0 < r) (hrd : r < d)
    (hb : (⊥ : Completed n d r) ⋖ (B : Completed n d r))
    (hkey : atomKey A < atomKey B)
    {f : Fin A.blockCount → Fin q} {g : Fin B.blockCount → Fin q}
    (hf : Monotone f) (hg : Monotone g) (hgs : Surjective g)
    (hfg : ∀ x, f (A.blockOf x) = g (B.blockOf x))
    (hmod : ∀ j, (fiber f j).card ≡ (fiber g j).card [MOD period d r])
    (hlarge : ∀ j, (fiber g j).card = 1 ∨ period d r + 1 ≤ (fiber g j).card) :
    ∃ (i : ℕ) (hi : i + period d r < B.blockCount), ConstantWindow g i ∧
      ∃ T : Part n d r, T ≤ window B hrd i hi ∧ atomKey T < atomKey B := by
  by_contra h
  exact normalized_first (by omega) hf hg hfg hmod
    (normalized_of_no_window hr hrd hb hg hgs hlarge (fun i hi hc T hT ht =>
      h ⟨i,hi,hc,T,hT,ht⟩)) hkey

theorem early_atom {B T Z : Part n d r} (hB : B ⋖ Z) (hT : T ≤ Z)
    (hkey : atomKey T < atomKey B) :
    ∃ c : BottomAtoms n d r, c.val < (Z : Completed n d r) ∧
      ∀ b : BottomAtoms n d r, (B : Completed n d r) = b.val → Before (bottomOrder n d r) c b := by
  obtain ⟨c,hc,hct⟩ := exists_covBy_le_of_lt (WithBot.bot_lt_coe
    (T : WithTop (Part n d r)) : (⊥ : Completed n d r) < (T : Completed n d r))
  have hcz := hct.trans (native_le_coe hT)
  have hzt : (Z : Completed n d r) < ⊤ := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top Z)
  obtain ⟨C,hC⟩ := native_of_between hc.lt (hcz.trans_lt hzt)
  rw [← hC] at hct
  have hCT : C ≤ T := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hct)
  have hcB := (key_antitone hCT).trans_lt hkey
  refine ⟨⟨c,hc⟩, lt_of_le_of_ne hcz (fun he => ?_), fun b hB' => ?_⟩
  · have he' : C = Z := WithTop.coe_injective (WithBot.coe_injective (hC.trans he))
    rw [he'] at hcB
    exact lt_irrefl _ ((key_antitone hB.lt.le).trans_lt hcB)
  · exact (bottom_before ⟨c,hc⟩ b hC hB').mpr hcB

theorem bottom_r2 (hr : 0 < r) (hrd : r < d) : R2 (bottomOrder n d r) := by
  intro a b hab Y haY hbY
  obtain ⟨A,hA⟩ := native_of_between a.property.lt (haY.trans_le le_top)
  obtain ⟨B,hB⟩ := native_of_between b.property.lt (hbY.trans_le le_top)
  have hb : (⊥ : Completed n d r) ⋖ (B : Completed n d r) := hB ▸ b.property
  have hkey := (bottom_before a b hA hB).mp hab
  have hm : 0 < period d r := by have := period_gt_one hr hrd; omega
  have hsmall : ∀ {U V : Part n d r}, U < V → period d r + 1 ≤ U.blockCount := by
    intro U V h
    have hc := count_lt_of_lt h
    have hmod := count_modEq (by omega : 0 < d) U V
    have hdiv := (Nat.modEq_iff_dvd' hc.le).mp hmod.symm
    have hdv : period d r ≤ U.blockCount - V.blockCount := Nat.le_of_dvd (by omega) hdiv
    have hp := V.blockCount_pos
    omega
  by_cases hy : Y = ⊤
  · subst Y
    by_cases hk : B.blockCount ≤ period d r
    · refine ⟨a, hab, ⊤, ⟨hbY, ?_⟩, haY, le_rfl⟩
      intro c hbc hct
      rw [← hB] at hbc
      obtain ⟨C,hC⟩ := native_of_between (hb.lt.trans hbc) hct
      rw [← hC] at hbc
      have hBC : B < C := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hbc)
      have h := hsmall hBC
      omega
    · let f : Fin A.blockCount → Fin 1 := fun _ => 0
      let g : Fin B.blockCount → Fin 1 := fun _ => 0
      have hF (j : Fin 1) : fiber f j = univ := by ext i; simp [fiber, f, Subsingleton.elim (0 : Fin 1) j]
      have hG (j : Fin 1) : fiber g j = univ := by ext i; simp [fiber, g, Subsingleton.elim (0 : Fin 1) j]
      obtain ⟨i, hi, _, T, hT, ht⟩ := find_earlier_cover hr hrd hb hkey
        (f := f) (g := g) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
        (fun j => ⟨⟨0, B.blockCount_pos⟩, Subsingleton.elim _ _⟩)
        (fun _ => rfl)
        (fun j => by simpa only [hF, hG, card_univ, Fintype.card_fin] using count_modEq (by omega) A B)
        (fun j => Or.inr (by rw [hG, card_univ, Fintype.card_fin]; omega))
      have hz := window_cover B hr hrd i hi
      obtain ⟨c, hcz, hcb⟩ := early_atom hz hT ht
      exact ⟨c, hcb b hB, _, hB ▸ WithBot.coe_covBy_coe.mpr (WithTop.coe_covBy_coe.mpr hz), hcz, le_top⟩
  · obtain ⟨Q,hQ⟩ := native_of_between (a.property.lt.trans haY) (lt_of_le_of_ne le_top hy)
    rw [← hA, ← hQ] at haY
    rw [← hB, ← hQ] at hbY
    have haQ : A ≤ Q := (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp haY)).le
    have hbQ : B ≤ Q := (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hbY)).le
    obtain ⟨f,hf,hfs,hfe⟩ := haQ
    obtain ⟨g,hg,hgs,hge⟩ := hbQ
    have hgf (j : Fin Q.blockCount) := quotient_fiber_mod (by omega : 0 < d) hrd hge j
    have hs (j : Fin Q.blockCount) : (fiber g j).card = 1 ∨ period d r + 1 ≤ (fiber g j).card := by
      rcases eq_or_ne (fiber g j).card 1 with he | he
      · exact Or.inl he
      · have hn : 0 < (fiber g j).card := card_pos.mpr ((hgs j).imp fun _ h => mem_fiber.mpr h)
        have ha : 1 < (fiber g j).card := by omega
        have hv := (Nat.modEq_iff_dvd' ha.le).mp (hgf j).symm
        have := Nat.le_of_dvd (by omega) hv
        exact Or.inr (by omega)
    obtain ⟨i,hi,hconst,T,hT,ht⟩ := find_earlier_cover hr hrd hb hkey hf hg hgs
      (fun x => (hfe x).trans (hge x).symm)
      (fun j => (quotient_fiber_mod (by omega) hrd hfe j).trans (hgf j).symm) hs
    have hz := window_cover B hr hrd i hi
    have hy' := window_to_native hrd i hi ⟨g,hg,hgs,hge⟩ hge
      (fun a b ha ha' hb hb' => hconst a b (mem_windowIndices.mpr ⟨ha,ha'⟩)
        (mem_windowIndices.mpr ⟨hb,hb'⟩))
    obtain ⟨c, hcz, hcb⟩ := early_atom hz hT ht
    refine ⟨c, hcb b hB, (window B hrd i hi : Completed n d r), ?_, hcz, ?_⟩
    · rw [← hB]
      exact WithBot.coe_covBy_coe.mpr (WithTop.coe_covBy_coe.mpr hz)
    · rw [← hQ]
      exact native_le_coe hy'

theorem residue_shellable (hr : 0 < r) (hrd : r < d) : saganSundaramQ67Shellable n d r := by
  classical
  let : Fintype (Completed n d r) := Fintype.ofFinite _
  have hrao := recursive_of_r2 (bottomOrder n d r) (bottom_r2 hr hrd)
    (fun p hp => local_above_bottom hr hrd p hp)
  obtain ⟨o,ho,_⟩ := AtomOrdering.exists_rooted_cover_order hrao
  exact shellable_of_rao o ho

end ResidueShelling
end
