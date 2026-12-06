/-
Lean-first (no Rocq counterpart).

The proof of `apply`: Go's guard is split on `writes(op.Kind)`, `writable` and the kind
(`applyA_bad`, `applyA_ok`); each allowed path through the two switches is one bullet, its result
computed from `applyOkA` by the path's facts. A new state is a fresh copy of the outer map
(`copyState`), changed and persisted (`stateOwn_insert`, `stateOwn_delete`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.apply
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.writes
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dump
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyState
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyBucket
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rangeOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upTo
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.pairs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem apply.wp_proof (wp_writes : writes.spec (GF := GF) (hG := hG))
    (wp_dump : dump.spec (GF := GF) (hG := hG))
    (wp_copyState : copyState.spec (GF := GF) (hG := hG))
    (wp_copyBucket : copyBucket.spec (GF := GF) (hG := hG))
    (wp_rangeOf : rangeOf.spec (GF := GF) (hG := hG))
    (wp_upTo : upTo.spec (GF := GF) (hG := hG))
    (wp_pairs : pairs.spec (GF := GF) (hG := hG)) :
    apply.spec (GF := GF) (hG := hG) := by
  intro l D w op
  wp_start as Hs
  unfold stateRep stateOwn
  icases Hs with ⟨%M, #Hl, %Hdom, #Hbk⟩
  try wp_auto
  wp_apply wp_writes
  try wp_auto
  cases hwr : writesA op.Kind' <;> cases w <;> (try wp_auto) <;> (repeat' wp_if_destruct)
  all_goals try (
    first
    | rw [applyA_bad D true op (by unfold kSnapshot; simp_all)]
    | rw [applyA_bad D false op (by unfold kSnapshot; simp_all)]
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    done)
  all_goals (
    first
    | rw [applyA_ok D true op (by unfold kSnapshot; simp_all)]
    | rw [applyA_ok D false op (by unfold kSnapshot; simp_all)])
  all_goals (
    wp_apply (wp_map_lookup2 (K := GoString) (V := GoMap)) $$ Hl
    iintro -
    try wp_auto
    repeat' wp_if_destruct)
  all_goals try (exfalso; simp_all [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket]; done)
  · have happ : applyOkA D op =
        (D, { dump := dumpA D }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    ihave Hst : stateOwn (GF := GF) DFrac.discard l D $$ []
    · unfold stateOwn
      iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    wp_apply wp_dump l D DFrac.discard $$ [$Hst] as %dsl ⟨-, Hd⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_dump
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hd
  · have happ : applyOkA D op =
        (D, { dump := dumpA D }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    ihave Hst : stateOwn (GF := GF) DFrac.discard l D $$ []
    · unfold stateOwn
      iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    wp_apply wp_dump l D DFrac.discard $$ [$Hst] as %dsl ⟨-, Hd⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_dump
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hd
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { found := (bk !! op.Key').isSome, val := (bk !! op.Key').getD [] }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply (wp_map_lookup2 (K := GoString) (V := GoString)) $$ Hml
    iintro -
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := rangeA bk op }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_rangeOf ml bk DFrac.discard op $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := upToA bk op }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_upTo ml bk DFrac.discard op $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := bktEnts bk }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_pairs ml bk DFrac.discard $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.1
      (by rw [← Hdom]; exact ‹(M !! op.Bucket').isSome = true›)
    have happ : applyOkA D op =
        (D, { code := cBad }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, { code := cNoBucket }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, { dump := dumpA D }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    ihave Hst : stateOwn (GF := GF) DFrac.discard l D $$ []
    · unfold stateOwn
      iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    wp_apply wp_dump l D DFrac.discard $$ [$Hst] as %dsl ⟨-, Hd⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_dump
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hd
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { found := (bk !! op.Key').isSome, val := (bk !! op.Key').getD [] }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply (wp_map_lookup2 (K := GoString) (V := GoString)) $$ Hml
    iintro -
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := rangeA bk op }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_rangeOf ml bk DFrac.discard op $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := upToA bk op }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_upTo ml bk DFrac.discard op $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (D, { pairs := bktEnts bk }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_pairs ml bk DFrac.discard $$ [$Hml] as %rsl ⟨-, Hp⟩
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_pairs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hp
  · obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.1
      (by rw [← Hdom]; exact ‹(M !! op.Bucket').isSome = true›)
    have happ : applyOkA D op =
        (D, { code := cBad }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, { code := cNoBucket }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, {}) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (GMap.insert op.Bucket' ∅ D, {}) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_copyState l M DFrac.discard $$ [$Hl] as %c ⟨-, Hc⟩
    try wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := GoString)) as %nm Hnm
    try wp_auto
    iapply wp_fupd
    wp_apply wp_mapInsert $$ Hc as Hc
    imod (ownMap_persist _ _ _) $$ Hc with #Hc
    imod (ownMap_persist _ _ _) $$ Hnm with #Hnm
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · have hst := stateOwn_insert (GF := GF) c M D op.Bucket' nm (∅)
      unfold stateOwn at hst
      iapply hst
      isplitr; · ipureintro; exact Hdom
      isplitr; · iexact Hc
      isplitr; · iexact Hnm
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (GMap.delete op.Bucket' D, { found := true }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_copyState l M DFrac.discard $$ [$Hl] as %c ⟨-, Hc⟩
    try wp_auto
    iapply wp_fupd
    wp_apply (wp_mapDelete_underlying (K := GoString) (V := GoMap) (t := state.ty)) $$ Hc as Hc
    imod (ownMap_persist _ _ _) $$ Hc with #Hc
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · have hst := stateOwn_delete (GF := GF) c M D op.Bucket'
      unfold stateOwn at hst
      iapply hst
      isplitr; · ipureintro; exact Hdom
      isplitr; · iexact Hc
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, {}) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (GMap.insert op.Bucket' (GMap.insert op.Key' op.Val' bk) D, {}) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_copyBucket ml bk DFrac.discard $$ [$Hml] as %nb ⟨-, Hnb⟩
    try wp_auto
    wp_apply wp_mapInsert $$ Hnb as Hnb
    try wp_auto
    wp_apply wp_copyState l M DFrac.discard $$ [$Hl] as %c ⟨-, Hc⟩
    try wp_auto
    iapply wp_fupd
    wp_apply wp_mapInsert $$ Hc as Hc
    imod (ownMap_persist _ _ _) $$ Hc with #Hc
    imod (ownMap_persist _ _ _) $$ Hnb with #Hnb
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · have hst := stateOwn_insert (GF := GF) c M D op.Bucket' nb (GMap.insert op.Key' op.Val' bk)
      unfold stateOwn at hst
      iapply hst
      isplitr; · ipureintro; exact Hdom
      isplitr; · iexact Hc
      isplitr; · iexact Hnb
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 ‹(M !! op.Bucket').isSome = true›
    rw [hml, Option.getD_some]
    ihave Hb := Hbk $$ %op.Bucket' %ml %hml
    icases Hb with ⟨%bk, %hbk, #Hml⟩
    have happ : applyOkA D op =
        (GMap.insert op.Bucket' (GMap.delete op.Key' bk) D, {}) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    wp_apply wp_copyBucket ml bk DFrac.discard $$ [$Hml] as %nb ⟨-, Hnb⟩
    try wp_auto
    wp_apply (wp_mapDelete (K := GoString) (V := GoString)) $$ Hnb as Hnb
    try wp_auto
    wp_apply wp_copyState l M DFrac.discard $$ [$Hl] as %c ⟨-, Hc⟩
    try wp_auto
    iapply wp_fupd
    wp_apply wp_mapInsert $$ Hc as Hc
    imod (ownMap_persist _ _ _) $$ Hc with #Hc
    imod (ownMap_persist _ _ _) $$ Hnb with #Hnb
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · have hst := stateOwn_insert (GF := GF) c M D op.Bucket' nb (GMap.delete op.Key' bk)
      unfold stateOwn at hst
      iapply hst
      isplitr; · ipureintro; exact Hdom
      isplitr; · iexact Hc
      isplitr; · iexact Hnb
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have happ : applyOkA D op =
        (D, { code := cNoBucket }) := by
      unfold applyOkA
      simp_all [kGet, kRange, kUpTo, kForEach, kHash, kSnapshot, kPut, kDelete,
        kCreateBucket, kDeleteBucket]
    rw [happ]
    try wp_auto
    iapply HΦ
    isplitr
    · iexists M
      isplitr; · iexact Hl
      isplitr; · ipureintro; exact Hdom
      iexact Hbk
    iapply resOwn_plain
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
