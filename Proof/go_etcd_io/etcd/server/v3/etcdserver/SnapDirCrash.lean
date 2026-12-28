/-
**The snapshot directory across a crash** (D6-T6, P7, 2026-11-25; `notes/etcd-dist-d6.md` §T6, rounds 1-4).
Lean-first. A defs module: the crash law of the snapshot directory's invariant (`snapDirKeep`,
`Proof/.../rafthttp/Net.lean`), which the member's crash law (T7, `memberGen_crash_law_holds`) applies.

What Go does (fork `8c28a4296`, `server/etcdserver/api/snap/`): `SaveDBFrom` writes a temporary file, syncs
it, links it at `<index>.snap.db` and syncs the directory before returning; `ReleaseSnapDBs` removes files
below an index with no sync. So after a crash a saved file is there, whole; a file linked but not yet synced
is there, whole, or absent; a removed file may be back (`nonissues/etcd-snapdb-removed-before-dirsync.md`).
The invariant's body (`snapDirBody`) records exactly that: saved (`E`) means durable (`fileAtDurS`, settled), the
other files are pending (`fileAtPend`), the free names are free in every crash (`fileFreeDur`), a saved index
without a file has a slot: taken out to be renamed (held, moved), or gone, with its removal fact `Rm`
(`rafthttp/SnapSlot.lean`).

* `snapSlot sd J V i`: the new generation's claim on index `i`'s name in the snapshot directory `J`, fresh
  (`namesOf V`, nothing logged), with its path and a share of its call permission: what the member's
  restart carves from the new generation's claim on the directory.
* `snapDirKept R V' sd` (persistent, T7's obligation): the crash kept the snapshot directory, i.e. every
  directory the old generation resolves `sd` to (`osPathS`) is the one the crashed tree resolves it to
  (`lookupH R V' sd`). True of Go: `TouchDirAll(MemberDir())` and `TouchDirAll(SnapDir())` sync the parent
  of each directory they make (`fileutil.go:49-85`, F-N2) and ext4 commits the whole journal (coordinator's
  decision (b) on #50, 2026-11-25: a premise, not a field of `snap.snapDirOwn`).
* `snapDir_crash.law` (proved at the end of `SnapDirRaw.lean`, `snapDir_crash_law_holds`): from the old generation's `snapDirKeep` (with `crashed`
  and a later credit), the removal facts' weakening `Rm → Rm'` and the image's `img → img'`, `snapDirKept`, the file system's restart
  resources (`crashRest`) and the new generation's `snap.snapDirOwn` and slots, the new generation's
  `snapDirKeep` at `Rm'`, with the files it kept taken from `crashRest`. Per index (`stepG_index`, `SnapDirRaw.lean`): a durable
  file comes back whole under its name; a pending one comes back whole (and stays pending) or is gone (its
  name then free); a free name stays free; the name of a saved index without a file is dropped.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirTmp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepR
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapCrash

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ### Options as resources -/

section opt
variable {PROP : Type _} [BI PROP] [BIAffine PROP]

/-- `Φ i x` when `f i = some x`, nothing otherwise. -/
def optF {α : Type} (f : w64 → Option α) (Φ : w64 → α → PROP) (i : w64) : PROP :=
  match f i with
  | some x => Φ i x
  | none => emp

theorem optF_some {α : Type} {f : w64 → Option α} {Φ : w64 → α → PROP} {i : w64} {x : α}
    (h : f i = some x) : optF f Φ i = Φ i x := by
  unfold optF; rw [h]

theorem optF_none {α : Type} {f : w64 → Option α} {Φ : w64 → α → PROP} {i : w64}
    (h : f i = none) : optF f Φ i = emp := by
  unfold optF; rw [h]

/-- A big separating conjunction over a list, its terms equal on the list's elements. -/
theorem sepL_congr (Φ Ψ : w64 → PROP) : ∀ (l : List w64), (∀ k ∈ l, Φ k = Ψ k) →
    ([∗list] k ∈ l, Φ k) ⊢ [∗list] k ∈ l, Ψ k
  | [], _ => .rfl
  | k :: l, h => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hk, H⟩
    iapply BigSepL.bigSepL_cons.2
    rw [← h k (List.mem_cons_self ..)]
    iframe Hk
    iapply sepL_congr Φ Ψ l (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) $$ H

/-- A map's big separating conjunction, over a duplicate-free list having its keys. -/
theorem map_toList {α : Type} (Φ : w64 → α → PROP) :
    ∀ (l : List w64) (M : GMap w64 α), l.Nodup → (∀ i, M !! i ≠ none → i ∈ l) →
    ([∗map] i ↦ x ∈ M, Φ i x) ⊢ [∗list] i ∈ l, optF (M !! ·) Φ i
  | [], M, _, hM => by
    have hM0 : M = ∅ := GMap.ext (fun i => by
      rw [GMap.lookup_empty]
      cases h : M !! i with
      | none => rfl
      | some _ => exact absurd (hM i (by rw [h]; simp)) (by simp))
    subst hM0
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | i :: l, M, hl, hM => by
    have hl' := List.nodup_cons.1 hl
    cases hMi : M !! i with
    | none =>
      have hM' : ∀ k, M !! k ≠ none → k ∈ l := fun k hk => by
        rcases List.mem_cons.1 (hM k hk) with rfl | h
        · exact absurd hMi hk
        · exact h
      iintro H
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · rw [optF_none (f := (M !! ·)) hMi]; iempintro
      iapply map_toList Φ l M hl'.2 hM' $$ H
    | some x =>
      have hM' : ∀ k, (GMap.delete i M) !! k ≠ none → k ∈ l := fun k hk => by
        by_cases hik : i = k
        · subst hik; exact absurd (GMap.lookup_delete M i) hk
        · rw [GMap.lookup_delete_ne M hik] at hk
          rcases List.mem_cons.1 (hM k hk) with rfl | h
          · exact absurd rfl hik
          · exact h
      iintro H
      icases (BigSepM.bigSepM_delete (Φ := Φ) hMi).1 $$ H with ⟨Hi, H⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hi]
      · rw [optF_some (f := (M !! ·)) hMi]; iexact Hi
      ihave H := map_toList Φ l (GMap.delete i M) hl'.2 hM' $$ H
      iapply sepL_congr _ _ l (fun k hk => by
        have hik : i ≠ k := fun h => hl'.1 (by rw [h]; exact hk)
        unfold optF
        simp only [GMap.lookup_delete_ne M hik]) $$ H

/-- A big separating conjunction over a duplicate-free list, as one over the map of the list's
elements to `f`'s values. -/
theorem list_toMap {α : Type} (f : w64 → Option α) (Φ : w64 → α → PROP) :
    ∀ (l : List w64), l.Nodup →
    ([∗list] i ∈ l, optF f Φ i) ⊢ ∃ M : GMap w64 α, ⌜∀ i, i ∈ l → M !! i = f i⌝ ∗
      ⌜∀ i, i ∉ l → M !! i = none⌝ ∗ [∗map] i ↦ x ∈ M, Φ i x
  | [], _ => by
    iintro -
    iexists ∅
    isplitr
    · ipureintro; intro i h; simp at h
    isplitr
    · ipureintro; intro i _; exact GMap.lookup_empty i
    iapply BigSepM.bigSepM_empty.2; iempintro
  | i :: l, hl => by
    have hl' := List.nodup_cons.1 hl
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hi, H⟩
    icases list_toMap f Φ l hl'.2 $$ H with ⟨%M, %hM, %hM', HM⟩
    have hMi : M !! i = none := hM' i hl'.1
    cases hfi : f i with
    | none =>
      iexists M
      isplitr
      · ipureintro; intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · rw [hMi, hfi]
        · exact hM k hk
      isplitr
      · ipureintro; intro k hk; exact hM' k (fun h => hk (List.mem_cons_of_mem _ h))
      iexact HM
    | some x =>
      rw [optF_some hfi]
      iexists GMap.insert i x M
      isplitr
      · ipureintro; intro k hk
        by_cases hik : i = k
        · subst hik; rw [GMap.lookup_insert, hfi]
        · rw [GMap.lookup_insert_ne _ _ hik]
          rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd rfl hik
          · exact hM k hk
      isplitr
      · ipureintro; intro k hk
        have hik : i ≠ k := fun h => hk (by rw [← h]; exact List.mem_cons_self ..)
        rw [GMap.lookup_insert_ne _ _ hik]; exact hM' k (fun h => hk (List.mem_cons_of_mem _ h))
      iapply (BigSepM.bigSepM_insert hMi).2
      iframe Hi HM

end opt

/-! ### The new generation's slots and T7's obligation -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `snapSlot` at the file extension's instances. -/
def snapSlotF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (sd : GoString) (J : Ino) (V : Hist)
    (i : w64) : IProp GF :=
  iprop(∃ (R : Roots) (dq : DFrac) (qc : Qp), osInv ∗ osSharedInv R ∗ osPathS R sd dq J ∗
    osCallPerm (callKey R sd) qc ∗
    osNames J (.only [snap.snapDBName i]) (DFrac.own 1) (namesOf V J (.only [snap.snapDBName i])) ∗
    ⌜PathFits (snap.snapDBPath sd i)⌝)

/-- **The generation's fresh claim on index `i`'s name in the snapshot directory `J`** (see the file
header), at the program's instances (`backend.onFs`). -/
def snapSlot (sd : GoString) (J : Ino) (V : Hist) (i : w64) : IProp GF := onFs (snapSlotF sd J V i)

/-- `snapDirKept` at the file extension's instances. -/
def snapDirKeptF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (V' : Hist)
    (sd : GoString) : IProp GF :=
  iprop(□ ∀ (dq : DFrac) (j : Ino), osPathS R sd dq j -∗ ⌜lookupH R V' sd = some (.dir j)⌝)

/-- **The crash kept the snapshot directory** (persistent; T7's obligation, see the file header): every
directory this generation resolves `sd` to is the one the crashed tree `V'` (under the roots `R`)
resolves it to. (D-T7-1, 2026-11-25, approved by coordinator-E on #50, 15:22:46Z items 3-5; ledger "T6's
`snapDirKept` is unprovable as stated": at the law's own roots `R`; until then over the roots `R0` of any
shared invariant, which nothing relates to `R` without an update. The callers get `R0 = R` from
`crashRest_roots`.) -/
def snapDirKept (R : Roots) (V' : Hist) (sd : GoString) : IProp GF := onFs (snapDirKeptF R V' sd)

instance snapDirKeptF_persistent [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (V' : Hist)
    (sd : GoString) : Persistent (snapDirKeptF (GF := GF) R V' sd) := by
  unfold snapDirKeptF; infer_instance

end defs

/-! ### Names of snapshot files -/

section step
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

theorem child_inj {d d' b b' : GoString} (hb : NameOk b) (hb' : NameOk b')
    (h : child d b = child d' b') : d = d' ∧ b = b' := by
  have h1 := congrArg baseOf h
  rw [baseOf_child' _ _ hb, baseOf_child' _ _ hb'] at h1
  subst h1
  have h2 := congrArg parentOf h
  rw [parentOf_child' _ _ hb, parentOf_child' _ _ hb] at h2
  exact ⟨Option.some.inj h2, rfl⟩

end step


/-! ### Every index across the crash -/

section pureKeep
variable [GooseExts]

open Classical in
/-- Index `i`'s file is kept: the crashed tree names something there, or the index was saved (durable). -/
def keepP (V' : Hist) (J : Ino) (E : GMap w64 Unit) (i : w64) : Prop :=
  (V'.now.entry J (snap.snapDBName i)).isSome ∨ E !! i ≠ none

open Classical in
/-- The new generation's files: the old ones kept. -/
def keepM (V' : Hist) (J : Ino) (E : GMap w64 Unit) (M : GMap w64 Data) (i : w64) : Option Data :=
  match M !! i with
  | some D => if keepP V' J E i then some D else none
  | none => none

open Classical in
/-- The new generation's free names: the old ones, and the names of the pending files gone. -/
def keepF (V' : Hist) (J : Ino) (E : GMap w64 Unit) (M : GMap w64 Data) (F : GMap w64 Unit)
    (i : w64) : Option Unit :=
  match M !! i with
  | some _ => if keepP V' J E i then none else some ()
  | none => F !! i

end pureKeep

/-! ### The law -/

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The generation `L` at the statement's Go context `lctx` (`etcd_dist.atCtx`'s shape): so that the
program's instances over `lctx` (`go.Semantics`, the file extension's `FsCtx`) apply at it. -/
abbrev atC (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-- The crash token and the directory arm it protects. Reading the arm
returns a way to close it with the very same fields. A pinned prefix
covers all names, an open carved directory needs the member's reader. -/
def keepInput (L : GooseLocalGS GF) (sd : GoString) (γd γt : GName) (img : w64 → Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iprop(∃ (γk γh : GName) (P : IProp GF),
    inv (snapDirNh γh) iprop(P ∗ (snapDirBody sd γd γt img Rm ∨ crashed (hC := L.goose_crashGS) ∗ token γk)) ∗ token γk ∗
    (P -∗ ∃ (J : Ino) (h : NamesH) (xs : List GoString),
      onFs (dirFields L xs sd J h) ∗ (onFs (dirFields L xs sd J h) -∗ P) ∗
      (⌜xs = snap.snapDirNames⌝ ∨ ⌜xs = snap.snapDirNames ++ defragTmpList⌝ ∗ tmpAccess L sd)))

/-- Adapter for the two arms after cleanup is allowed to carve the
temporary names. The gate is needed only after observing the open
marker. In particular a crash during prefix cleanup needs no ticket. -/
theorem keepInput_split (L : GooseLocalGS GF) (sd : GoString) (γd γt γk γl γh : GName)
    (img : w64 → Data → IProp GF) (Rm : SnapRel GF) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    inv (snapDirNh γh) iprop((∃ (J : Ino) (h : NamesH),
      (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∨
      (onFs (dirFields L (snap.snapDirNames ++ defragTmpList) sd J h) ∗ snapDirOpen γl ∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) ∗ snapTouchOwn h)) ∗
      (snapDirBody sd γd γt img Rm ∨ crashed (hC := L.goose_crashGS) ∗ token γk)) ∗
      token γk ∗ (snapDirOpen γl -∗ tmpAccess L sd) ⊢ keepInput L sd γd γt img Rm := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  unfold keepInput
  iintro ⟨#Hi, Htok, Haccess⟩
  iexists γk, γh, iprop(∃ (J : Ino) (h : NamesH),
    (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∨
    (onFs (dirFields L (snap.snapDirNames ++ defragTmpList) sd J h) ∗ snapDirOpen γl ∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) ∗ snapTouchOwn h))
  iframe Hi Htok
  iintro ⟨%J, %h, Ha⟩
  icases Ha with (⟨Hd, Hm⟩ | ⟨Hd, #Ho, Hm⟩)
  · iexists J, h, snap.snapDirNames
    isplitl [Hd]; · iExactEq Hd; rfl
    isplitl [Hm]
    · iintro Hd; iexists J, h; ileft; iframe Hm; iExactEq Hd; rfl
    ileft; ipureintro; rfl
  iexists J, h, snap.snapDirNames ++ defragTmpList
  iframe Hd
  isplitl [Hm]
  · iintro Hd; iexists J, h; iright; iframe Hd Ho Hm
  iright
  isplitr; · ipureintro; rfl
  iapply Haccess $$ Ho


/-- (row 6b-2, 2026-12-19) **The crash frame's keep is the crash law's input** (`keepInput_split` at the keep's own
names): the keep's reader (`snapDirKeepR`) is what an open arm, whose claim omits the defragmentation names, needs.
In place of `keepInput_whole` (the uncarved invariant's), unprovable over the carved arm. -/
theorem keepInput_keepR (L : GooseLocalGS GF) (sd : GoString) (γd : GName) (img : w64 → Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirKeepR (hG := ⟨G, L⟩) sd γd img Rm ⊢ ∃ γt : GName, keepInput L sd γd γt img Rm := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  unfold snapDirKeepR
  iintro ⟨%γt, %γk, %γl, %γh, #Hi, Htok, #Hacc⟩
  iexists γt
  iapply keepInput_split L sd γd γt γk γl γh img Rm
  isplitr
  · iapply (show (inv (snapDirNh γh) (snapDirInvK (hG := ⟨G, L⟩) sd γd γt γk γl γh img Rm) : IProp GF) ⊢
        inv (snapDirNh γh) iprop((∃ (J : Ino) (h : NamesH),
          (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∨
          (onFs (dirFields L (snap.snapDirNames ++ defragTmpList) sd J h) ∗ snapDirOpen γl ∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) ∗ snapTouchOwn h)) ∗
          (snapDirBody sd γd γt img Rm ∨ crashed (hC := L.goose_crashGS) ∗ token γk)) from .rfl)
    iexact Hi
  iframe Htok
  iintro Ho
  iapply Hacc $$ Ho

/-- **The snapshot directory's crash law** (D6-T6; see the file header). For the old generation `L` and the
new `L'` of a crash (both at the statement's Go context, `atC`) whose crashed history is `V'` (nothing
logged) under the roots `R`, at the program's file-extension instances (`c`, `c'`: the one `FsCtx`, seen
from each generation): the old generation's invariant with its crash token (`snapDirKeep`), its `crashed`
and a later credit; the removal facts' weakening `Rm → Rm'` (a plain persistent wand: the body keeps one
for every index); **a file taken out and not yet durably renamed** (its slot is held or moved): the directory
gives the slot's hold for the new generation's removal fact, so the index is not among the new files, whatever the crash
left at its name (an owner that wants a file whose rename the crash lost back uses `snapDir_crashOpen`/`snapDir_crashFin`,
`SnapDirRaw.lean`); and the image facts' `img → img'` (the body keeps them persistent; the member's
crash law passes `srvImageM_gen`, the image at the old generation's ghost state to the new one's: the
coordinator's option (a), 2026-11-25); T7's obligation that the crash kept the directory (`snapDirKept`: `sd` resolves to the
same directory `J` in the crashed tree, `lookupH R V' sd = some (.dir J)`, which Go provides by
`TouchDirAll`'s syncs of the parents of `member` and `snap`, F-N2); the old generation's view of the roots
and the file system's restart resources (`crashRest`, whose taken files `D` are not named at `J`'s
snapshot names); and the new generation's right on the directory at its fresh claim (`snap.snapDirOwnRaw`,
nothing logged; F1, 2026-12-04, etcd-grove-03's OK on #50 7402458574: the law gives `snap.snapDirOwn`'s
no-directory fact itself, from the old generation's claim and the crash) and its fresh claim on every index's
name (`snapSlot`, nothing logged). Gives the new generation's invariant with its crash
token, at `img'` and `Rm'`, and the restart resources with the kept files `D'` taken. (F1 option 2, 2026-12-04, #50
7422122844, approved by coordinator-E 7420468359 and etcd-grove-03 7422252074) The new invariant is allocated pinned
(its arm the pin's half at the fresh claim's history), and the law also gives the restart's prefix handle
(`snapDirPre`: the pin's other half and the prefix's token), for `bootstrapSnapshot`'s restart arm to clean the
directory with; the old invariant's arm is ignored (a crash during a prefix is a crash). (F1 option 2, phase B,
2026-12-04, ledger) The prefix's handle holds the leftover probe file (`snapTouchOwn`): a file the crashed tree names
at `J`'s `.touch` (none of the taken files `D`) is taken from `crashRest` whole (`trFile`). -/
abbrev snapDir_crash.law : Prop :=
  ∀ (L L' : GooseLocalGS GF) (c : FsCtx GF) (c' : FsCtx GF)
    (Q : OsState → OsState → Prop) (tt : Bool) (V' : Hist)
    (D : List Ino) (R : Roots) (J : Ino) (sd : GoString) (γd γt : GName) (img img' : w64 → Data → IProp GF)
    (Rm Rm' : SnapRel GF),
    theFs GF = some c → theFs GF = some c' →
    V'.2 = [] → lookupH R V' sd = some (.dir J) →
    (∀ x ∈ D, ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x)) →
    (∀ x ∈ D, V'.now.entry J go!".touch" ≠ some (.file x)) →
    ⊢ £ 1 -∗ keepInput (atC L) sd γd γt img Rm -∗ crashed (hC := (atC L).goose_crashGS) -∗
      □ (∀ j, Rm j -∗ Rm' j) -∗ (∀ j, Rm.hold j ={⊤}=∗ □ Rm' j) -∗ □ (∀ j Dt, img j Dt -∗ img' j Dt) -∗
      snapDirKept (hG := ⟨G, atC L⟩) R V' sd -∗
      (letI := FsCtx.S c; letI := FsCtx.ok c
       letI := FsCtx.has c
       iprop(osSharedInv (L := atC L) R ∗
        crashRest Q (gooseOsGS (L := atC L)) (gooseOsGS (L := atC L')) D tt V')) -∗
      snap.snapDirOwnRaw (hG := ⟨G, atC L'⟩) sd J V' -∗
      ([∗list] i ∈ snap.allW64, snapSlot (hG := ⟨G, atC L'⟩) sd J V' i) ={⊤}=∗
      ∃ D' : List Ino, snapDirKeepR (hG := ⟨G, atC L'⟩) sd γd img' Rm' ∗
        snapDirPre (hG := ⟨G, atC L'⟩) sd γd img' Rm'
          (letI := FsCtx.S c'; letI := FsCtx.has c'; etcd_dist.Skel.tmpCell (atC L') sd) ∗
        (letI := FsCtx.S c; letI := FsCtx.ok c
         letI := FsCtx.has c
         crashRest Q (gooseOsGS (L := atC L)) (gooseOsGS (L := atC L')) (D' ++ D) tt V')

/-- **A file a crash kept is held whole once taken** (`storage/wal/Crash.lean`'s `osFileStart_trFile`, restated here
to keep the WAL's crash module out of this one's imports). -/
theorem osFileStart_trFile' [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt]
    (L : GooseLocalGS GF) (i : Ino) (f : Fs.OsFile) :
    osFileStart (L := L) i f ⊢ trFile (hG := ⟨G, L⟩) i False := by
  unfold osFileStart trFile
  iintro ⟨Hm, Hb⟩
  iexists initMeta f, f.contents.map durB
  iframe Hm Hb
  isplitl []
  · unfold mcellsAny
    exact BigSepM.bigSepM_empty.2
  ipureintro
  refine ⟨by simp [initMeta, contents_length], fun h => h.elim, rfl, rfl, Nat.le_refl _,
    ⟨pageEnd f.size, rfl, le_pageEnd _⟩, fun h => h.elim⟩

/-- `snapSaved` is a ghost-map element of the global names: the same at every generation. -/
theorem snapSaved_gen (L L' : GooseLocalGS GF) (γd : GName) (i : w64) :
    snapSaved (hG := ⟨G, L⟩) γd i ⊢ snapSaved (hG := ⟨G, L'⟩) γd i := by
  unfold snapSaved; exact .rfl

/-- A generation's claim on the names `N` (nothing logged): every crash leaves each of them as the tree has it. -/
theorem namesOf_nil_valAfterN (V : Hist) (hV : V.2 = []) (j : Ino) (N : NameSet) (b : GoString) (hb : N.Mem b)
    (K : Nat → Prop) : (namesOf V j N).valAfter j K b = V.now.entry j b := by
  obtain ⟨m, l⟩ := V
  simp only at hV
  subst hV
  unfold NamesH.valAfter namesOf
  simp only [List.length_nil, List.range_zero, List.filterMap_nil, List.filter_nil,
    List.getLast?_nil]
  rw [restrictN_lookup _ _ _ hb, entsOf_lookup]
  rfl

section read
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]

theorem kept_readPath (L : GooseLocalGS GF) (R : Roots) (V : Hist) (sd : GoString) (E : CoPset) :
    snapDirKeptF (hG := ⟨G, L⟩) R V sd ⊢ readPath L R V sd E := by
  unfold snapDirKeptF readPath
  iintro #Hk %dq %j Hp
  ihave %h := Hk $$ Hp
  imodintro; iframe Hp; ipureintro; exact h

/-- All five crash rules open the directory once. The old directory
claim is restored under the same pin or open marker. The new generation
needs just the two facts about the crashed tree, never the old shares. -/
theorem keep_crash_read (ne : FsNoErrAll) (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    (D : List Ino) (tt : Bool) (V : Hist) (R : Roots) (J : Ino) (sd : GoString)
    (γd γt : GName) (img : w64 → Data → IProp GF) (Rm : SnapRel GF)
    (hJ : lookupH R V sd = some (.dir J)) :
    ⊢ £ 1 -∗ keepInput L sd γd γt img Rm -∗ crashed (hC := L.goose_crashGS) -∗
      readPath L R V sd (⊤ \ ↑snapDirN) -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ={⊤}=∗
      snapDirBody (hG := ⟨G, L⟩) sd γd γt img Rm ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ∗
      osPathS (L := L) R sd DFrac.discard J ∗ ⌜namesSafeAt V J (.except snap.snapDirNames)⌝ := by
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold keepInput
  iintro Hlc ⟨%γk, %γh, %P, #Hi, Htok, Hread⟩ #Hcrd HK #Hsh Hcr
  imod snapDirInv_acc (hG := ⟨G, L⟩) γh (E := ⊤) CoPset.subseteq_top $$ Hi with ⟨Ha, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Ha with Ha
  icases Ha with ⟨Ha, Hb⟩
  icases Hb with (Hb | ⟨-, Ht⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Ht
  icases Hread $$ Ha with ⟨%J0, %h, %xs, Hd, Hback, Htmp⟩
  isimp only [tmpAccess, onFs_some hfs] at Hd Hback Htmp
  imod dirFields_crash Q L L' D tt V R J J0 sd h hJ _ osShN_snapDirN xs
    $$ HK Hsh Hcr Hd [Htmp] with ⟨-, Hcr, Hd, #Hp, %hs⟩
  · icases Htmp with (Hwhole | ⟨Hxs, Htmp⟩)
    · ileft; iexact Hwhole
    iright; iframe Hxs
    ihave Hr := Htmp $$ %Q %L' %D %tt %V %R %J
    iExactEq Hr; rfl
  ihave Ha := Hback $$ Hd
  imod Hclose $$ [Ha Htok] with -
  · inext; iframe Ha
    iright; iframe Hcrd Htok
  imodintro
  iframe Hb Hcr Hp
  ipureintro; exact hs

end read


end law

end snapCrash
end EtcdGrove
end Perennial
