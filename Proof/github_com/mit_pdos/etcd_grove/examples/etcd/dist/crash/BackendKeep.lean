/- Lean-first (no Rocq counterpart).

# The server's backend keeps (K-2, 2026-12-03; `notes/k-1-keeps-survey.md` §3, decided by etcd-grove-03)

The concrete pieces the keep slot's backend keeps (`memberKbOf`/`memberKbcOf`, `MemberKeepSlot.lean`) are taken at,
in place of the binders `KeepB`/`KeepBc` (theorem A, `EtcdBootCOff.lean`, since A-2, 2026-12-03).

* `srvKB k Dl Dn`: the client payload the server runs its backend with (the crash mode's `KB`): T10's image payload
  `bkPayload` (each data a crash can leave is an image) and the snapshot counter's authority `monoNatAuthOwn k.γm`,
  which no other keep holds (`srvSnapKeepK` holds only its lower bounds; `memberImageRowsR` needs the authority).
  Its bound against the image's index (`snapRowB2`'s `c ≤ i + 1`, or the received-snapshot case) is not part of it
  yet: whether it rides in the payload or in the snapshot directory's invariant is `hBc`'s design (open).
* `KeepBc L k`: the **closed** backend keep (a stopped run's, `.restart true false`/`.stopped`): the durable file
  `fileHoldsMDur k.i0 k.Dn` that the crash-mode `DB.Close` leaves (`<<dbCrashKeep γ i0 Dl Dn>> db.Close()
  <<fileHoldsMDur i0 Dn>>`), the payload at `(Dn, Dn)`, and the name `db` in the snapshot directory `k.J`: its claim
  (`osNames`, exclusive) with its crash promise `nameCrash … (durNamed k.i0)`, as `fileAtCrashF` holds them
  (`backend/FileDur.lean`), so that `nameCrash_crash` gives the crashed tree's `db` entry. Never `False`: every
  piece is what a closed durable file under a durable name owns (`fileAtCrashF`'s own rows, at `durNamed`).
* `KeepB L k`: the **open** backend keep (`.first … true`, `.restart true true`): the backend's crash-mode commit
  invariant `cmtInvKc` (`cmtBodyK … ∨ (crashed ∗ token γt)`, the shape of `srvKeepInv`'s P4-4 option 1; K-10, by
  name: the backend runs with it, every opener refuting the crashed side with `notCrashed`), its token, and the
  name `db` as in `KeepBc`. The record `dbCrashKeep` is inside `cmtBodyK` (both its running and its stopped side),
  whose data the commits move; the crash handler opens the invariant with `crashed`, takes the body and closes it
  on the crashed side with the token.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalBootPin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Fs backend

section keeps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The consistent index stored in the data `D`** (as `metaTermOf` reads the term): `0` when the `meta` bucket
has no `consistent_index` key, otherwise its value's first 8 bytes, big-endian. The stored index of an image at
`i` (`imageRestAt`'s first row) is `i` (`metaIdxOf_encMeta`). -/
def metaIdxOf (D : Data) : w64 :=
  match dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes with
  | none => W64 0
  | some v => beToU64 (v.take 8)

/-- **The stored index of data whose meta `consistent_index` key is `encMeta i`** is `i`. -/
theorem metaIdxOf_encMeta {D : Data} {i : w64}
    (h : dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i) : metaIdxOf D = i := by
  unfold metaIdxOf
  rw [h]
  unfold encMeta
  by_cases h0 : i = W64 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- (I-S; ledger 87151a29347) **The data store's receipt of the index `j`** at the floor's name `γf`: a persistent
fragment of the recorded-receipt map whose name `γf`'s code carries (`rcAtF`, the second slot; the map's authority and
its row are the born data store's, `recRowB`). -/
def snapRecF (γf : GName) (j : w64) : IProp GF :=
  iprop(∃ γrc : GName, ⌜etcd_dist.Skel.rcAtF γf γrc⌝ ∗ ghostMapElem γrc j DFrac.discard ())

instance snapRecF_persistent (γf : GName) (j : w64) :
    Persistent (snapRecF (GF := GF) γf j) := by
  unfold snapRecF; infer_instance

instance snapRecF_timeless (γf : GName) (j : w64) :
    Timeless (snapRecF (GF := GF) γf j) := by
  unfold snapRecF; infer_instance

/-- **The snapshot index `j` is safe to restart from** (K-4, 2026-12-03; the server's `WalNamesK.sd`, the WAL's
hook for its snapshot records, `walSnapDur`): (ledger 87151a29347; I-S) the data store recorded it (`snapRecF`, its
receipt) and its `.snap.db` is saved in the member's directory `γd` (a received snapshot), or the backend's
durable-index floor `γf` reached `j` (the apply thread's own snapshot, made after the backend committed at `j`; a
received snapshot at an index already released). A saved file the store never recorded carries no claim. -/
def srvSnapSd [HeapGS HasLC.hasLC GF] (γd γf : GName) (j : w64) : IProp GF :=
  iprop((snapRecF γf j ∗ snapSaved γd j) ∨ monoNatLbOwn γf (uint.nat j))

/-- **The server's backend payload** (the crash mode's `KB`): the image of each data a crash can leave; the
snapshot counter's authority, at most one past the stored index of each data (`snapRowB2`'s `c ≤ i + 1`; K-3's
item 1); and the backend's durable-index floor's authority, at most the stored index of each data, whose lower
bounds are the WAL's snapshot hook `k.νk.sd` (`srvSnapSd`; K-3's item 2). The keeps' producers owe both bounds
(`notes/etcd-crash-t7.md` § "K-4", the plan). (d6 (C), 2026-12-08; coordinator-E #84 7518699000) And the two floors
of the lease's step 4 (`notes/lease-stage-b.md`, "One promotion per claim"; plan `d6-2b-3b4-plan.md` §3 step 4b): the
stored index's lower bounds at both data (`k.γq`, whose authority is the batch lock's, 4a′), and the persisted-index
floor's authority (`k.γpf`, the lease's `pf_m`), at most both data's index, as `γf`'s; raised at each sync
(`srvKB_sync`, output `srvOutK`), so that at a restart's data `D` (`srvKB_at`) `pf ≤ idx D`. -/
def srvKB [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) : IProp GF :=
  iprop(bkPayload k.γ k.ρo Dl Dn ∗
    (∃ c : Nat, monoNatAuthOwn k.γm 1 c ∗
      ⌜c ≤ uint.nat (metaIdxOf Dl) + 1 ∧ c ≤ uint.nat (metaIdxOf Dn) + 1⌝) ∗
    (∃ (γf : GName) (f : Nat), ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗ monoNatAuthOwn γf 1 f ∗
      ⌜f ≤ uint.nat (metaIdxOf Dl) ∧ f ≤ uint.nat (metaIdxOf Dn)⌝) ∗
    (monoNatLbOwn k.γq (uint.nat (metaIdxOf Dl)) ∗ monoNatLbOwn k.γq (uint.nat (metaIdxOf Dn))) ∗
    (∃ pf : Nat, monoNatAuthOwn k.γpf 1 pf ∗ ⌜pf ≤ uint.nat (metaIdxOf Dl) ∧ pf ≤ uint.nat (metaIdxOf Dn)⌝))

/-- (K-20) **The payload at one of its two data**: `srvKB k Dl Dn` holds at `(D, D)` for `D` either of them (its
images and bounds are per data). -/
theorem srvKB_at [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn D : Data) (hD : D = Dl ∨ D = Dn) :
    srvKB k Dl Dn ⊢ srvKB k D D := by
  unfold srvKB bkPayload
  iintro ⟨⟨#Hl, #Hn⟩, ⟨%c, Ha, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, ⟨#Hql, #Hqn⟩, ⟨%pf, Hpa, %hpf⟩⟩
  rcases hD with rfl | rfl
  · iframe Hl Hql
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; omega
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, by omega⟩
    · iexists pf; iframe Hpa; ipureintro; omega
  · iframe Hn Hqn
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; omega
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, by omega⟩
    · iexists pf; iframe Hpa; ipureintro; omega

/-- (d6 (C), 2026-12-08) **The payload's sync output**: the persisted-index floor at least the synced data's index
(`kbSyncI`'s output; what `ForceCommit`'s `bSynced` hands the apply thread, `notes/lease-stage-b.md`). -/
def srvOutK [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (D : Data) : IProp GF :=
  monoNatLbOwn k.γpf (uint.nat (metaIdxOf D))

instance srvOutK_persistent [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (D : Data) : Persistent (srvOutK k D) := by
  unfold srvOutK; infer_instance

/-- (d6 (C)) **The payload's certificate of a commit** (the relational form, d6 (3b)): the new committed data `S` is an
image at an index at least the old committed data's, with the stored index's lower bound at it (the floor half,
`kbIcLaw_floor`, once the batch lock holds `k.γq`'s authority, 4a′). -/
def srvICK [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dn S : Data) : IProp GF :=
  iprop(□ bkImgAny k.γ k.ρo S ∗ ⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
    monoNatLbOwn k.γq (uint.nat (metaIdxOf S)))

/-- (d6 (C)) **The payload's step law** (`kbStepI` at `srvICK`): the new pair names `S` and one of the old two; the
bounds of the counters and floors carry over to `S`, whose index is at least the old committed data's. -/
theorem srvKB_step [HeapGS HasLC.hasLC GF] (k : SrvKN GF) : ⊢ kbStepI (srvKB k) (srvICK k) := by
  unfold kbStepI
  imodintro
  iintro %Dl %Dn %S HK #HI
  unfold srvKB srvICK bkPayload
  iintro
  icases HK with ⟨⟨#Hl, #Hn⟩, ⟨%c, Ha, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, ⟨#Hql, #Hqn⟩, ⟨%pf, Hpa, %hpf⟩⟩
  icases HI with ⟨#HS, %hS, #HqS⟩
  imodintro
  by_cases hSn : S = Dn
  · subst hSn
    simp only [↓reduceIte]
    iframe Hl Hn Hql Hqn
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; exact hc
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, hf⟩
    · iexists pf; iframe Hpa; ipureintro; exact hpf
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS Hqn HqS
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; omega
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, by omega, by omega⟩
    · iexists pf; iframe Hpa; ipureintro; omega

/-- (d6 (C)) **The payload's resync** (`kbSyncI` at `srvOutK`): at `(Dn, Dn)` (its images and bounds are per data), the
persisted-index floor raised to `Dn`'s index, whose lower bound is the output. -/
theorem srvKB_sync [HeapGS HasLC.hasLC GF] (k : SrvKN GF) : ⊢ kbSyncI (srvKB k) (srvOutK k) := by
  unfold kbSyncI
  imodintro
  iintro %Dl %Dn HK
  ihave HK := srvKB_at k Dl Dn Dn (Or.inr rfl) $$ HK
  unfold srvKB srvOutK
  icases HK with ⟨Hp, Hc, Hf, Hq, ⟨%pf, Hpa, %hpf⟩⟩
  imod mono_nat_own_update (uint.nat (metaIdxOf Dn)) hpf.2 $$ Hpa with ⟨Hpa, #Hlb⟩
  imodintro
  iframe Hp Hc Hf Hq
  isplitl [Hpa]
  · iexists uint.nat (metaIdxOf Dn); iframe Hpa; ipureintro; omega
  · iintro !>; iexact Hlb

-- (hNS H3, 2026-12-07) `bkPreImage` moved down to etcdserver's `BootLeft.lean` (the first-start contract's law (O3)
-- names it), name and body unchanged.

/-- (d6 (3b) step 4c, step-0 read E, 2026-12-07) **A pre-image's stored index is 0**: neither `∅` nor
`CreateMetaBucket`'s data has a `consistent_index` key. -/
theorem bkPreImage_metaIdxOf {D : Data} (h : bkPreImage D) : metaIdxOf D = W64 0 := by
  unfold metaIdxOf
  rcases h with rfl | rfl
  · simp [dget]
  · rw [dget_insert]; simp

/-- (hF0e, #84 7467838421 T1) **A first start's data from `wal.Create` to the first image**: no stored consistent
index or term (`metaIs D (0, 0)`: both keys absent). (F12 (D1) dfix (b), 2026-12-10, coordinator-E #84 7594476060;
was `metaIdxOf D = 0`, which admits a malformed `consistent_index`, on which Go's `bootstrapBackend` panics, and says
nothing of `term`.) Go: no commit writes either key at index 0 (`unsafeUpdateConsistentIndex` and
`UnsafeUpdateConsistentIndexRaftTerm` return there, `schema/cindex.go:73-110`). -/
def bkBootData (D : Data) : Prop := metaIs D (W64 0, W64 0)

/-- Boot data's stored index is 0. -/
theorem bkBootData_metaIdxOf {D : Data} (h : bkBootData D) : metaIdxOf D = W64 0 :=
  metaIdxOf_encMeta (i := W64 0) h.1

/-- (M5kb, 2026-12-10; `DataCl.KBord`, SCAFFOLD "D10") **The payload's pair is ordered**: the committed data's stored
index is at least the fallback's, and a live fallback (`meta` present, `Robust.dbLive`) has a live commit. A pair of the
payload belongs to one open of one file, the fallback an earlier commit of it (`kbStepI`: `(Dl, Dn) ↦ (Dn or Dl, S)`,
`kbSyncI`: `(Dn, Dn)`, an open: `(D0, D0)`). -/
def kbOrd (Dl Dn : Data) : Prop :=
  uint.nat (metaIdxOf Dl) ≤ uint.nat (metaIdxOf Dn) ∧ (Robust.dbLive Dl → Robust.dbLive Dn)

theorem kbOrd_refl (D : Data) : kbOrd D D := ⟨Nat.le_refl _, id⟩

/-- (M5kb) **Data with a non-zero stored index is live**: its consistent-index key is under `meta`. -/
theorem dbLive_of_metaIdxOf {D : Data} (h : metaIdxOf D ≠ W64 0) : Robust.dbLive D := by
  unfold metaIdxOf at h
  unfold Robust.dbLive
  unfold dget at h
  rcases hD : D.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName with _ | m
  · rw [hD] at h; simp at h
  · have : (D !! go!"meta") = some m := hD
    rw [this]; rfl

/-- (hF0e, #84 7467838421 T1) **The server's payload, a first start's boot window included**: an image after
`wal.Create` (`srvKB`, with `γc` shot), or, before the first image (`γi` pending, half here), a pre-image
(`bkPreImage`) or boot data after `wal.Create` (`bkBootData`, `γc` shot). `srvKB`'s floor and `νk.sd` tie are in the
image branch only. (M5kb, 2026-12-10, `DataCl.KBord`'s obligations at the member, arm by arm) Each arm orders its pair
(`kbOrd`; `srvKBF_KBord`): (a) the image arm by `kbOrd` (Go: the stored index is written only by `ci.UnsafeSave`,
`cindex.go:120`, through `schema.UnsafeUpdateConsistentIndex`, whose spec's premise `index ≠ 0 → m.1 ≤ index` its
callers discharge, `commit_save_auR`; no commit deletes `meta`: `CreateMetaBucket` is `CreateBucketIfNotExists`,
`schema/cindex.go:30-34`, `defragdb` copies every bucket, `backend.go:830-836`, the only `UnsafeDeleteBucket` in
`server/` is `membership.go:70`'s `Cluster`); (b) the boot-data and (c) pre-image arms by liveness alone (both indices
are 0: `bkBootData`, `bkPreImage_metaIdxOf`); (c) excludes `(meta, ∅)`: the only step from a live pre-image is a defrag
of it (`bootstrap.go:321`), a fallback to an empty file is a new open. -/
def srvKBF [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) : IProp GF :=
  iprop(((∃ key : SrvOpenKeyT, dghostVar k.γc DFrac.discard (some key)) ∗ srvKB k Dl Dn ∗ ⌜kbOrd Dl Dn⌝) ∨
    (dghostVar k.γi (DFrac.own (1 : Qp).half) false ∗
      (⌜bkPreImage Dl ∧ bkPreImage Dn ∧ (Robust.dbLive Dl → Robust.dbLive Dn)⌝ ∨
        (∃ key : SrvOpenKeyT, dghostVar k.γc DFrac.discard (some key)) ∗
          ⌜bkBootData Dl ∧ bkBootData Dn ∧ (Robust.dbLive Dl → Robust.dbLive Dn)⌝)))

/-- (M5kb, 2026-12-10) **`DataCl.KBord` at the member's payload**: every arm of `srvKBF` orders its pair. -/
theorem srvKBF_KBord [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) :
    srvKBF k Dl Dn ⊢ ⌜kbOrd Dl Dn⌝ := by
  unfold srvKBF
  iintro (⟨-, -, %h⟩ | ⟨-, (%hp | ⟨-, %hb⟩)⟩)
  · ipureintro; exact h
  · ipureintro
    have h1 := bkPreImage_metaIdxOf hp.1
    have h2 := bkPreImage_metaIdxOf hp.2.1
    exact ⟨Nat.le_of_eq (by rw [h1, h2]), hp.2.2⟩
  · ipureintro
    have h1 : metaIdxOf Dl = W64 0 := bkBootData_metaIdxOf hb.1
    have h2 : metaIdxOf Dn = W64 0 := bkBootData_metaIdxOf hb.2.1
    exact ⟨Nat.le_of_eq (by rw [h1, h2]), hb.2.2⟩

/-- (hF0e) **`srvKBF` at one of its two data** (`srvKB_at`'s analogue): each branch is per data. -/
theorem srvKBF_at [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn D : Data) (hD : D = Dl ∨ D = Dn) :
    srvKBF k Dl Dn ⊢ srvKBF k D D := by
  unfold srvKBF
  iintro (⟨#Hc, HK, -⟩ | ⟨Hi, (%hp | ⟨#Hc, %hb⟩)⟩)
  · ileft
    iframe Hc
    isplitl [HK]
    · iapply srvKB_at k Dl Dn D hD $$ HK
    · ipureintro; exact kbOrd_refl D
  · iright
    iframe Hi
    ileft; ipureintro
    rcases hD with rfl | rfl
    · exact ⟨hp.1, hp.1, id⟩
    · exact ⟨hp.2.1, hp.2.1, id⟩
  · iright
    iframe Hi
    iright
    iframe Hc
    ipureintro
    rcases hD with rfl | rfl
    · exact ⟨hb.1, hb.1, id⟩
    · exact ⟨hb.2.1, hb.2.1, id⟩

/-- (hF0e D1) **`srvKBF` once the first image is committed is `srvKB`**: `γi` shot (`discard`, `true`) refutes the
boot window's branches (their half of `γi` is `false`). -/
theorem srvKBF_shot [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) :
    ⊢ dghostVar k.γi DFrac.discard true -∗ srvKBF k Dl Dn -∗ srvKB k Dl Dn := by
  unfold srvKBF
  iintro #Hs (⟨-, HK, -⟩ | ⟨Hi, -⟩)
  · iexact HK
  · ihave %h := dghostVar_agree k.γi _ _ _ _ $$ Hs Hi
    cases h

/-- (d6 (C), 2026-12-08) **The payload's resync, a first start's boot window included** (`kbSyncI (srvKBF k) (srvOutK
k)`): the image branch is `srvKB_sync`; the boot window's data are at index 0 (`bkPreImage_metaIdxOf`, `bkBootData`),
whose lower bound is free. -/
theorem srvKBF_sync [HeapGS HasLC.hasLC GF] (k : SrvKN GF) : ⊢ kbSyncI (srvKBF k) (srvOutK k) := by
  unfold kbSyncI
  imodintro
  iintro %Dl %Dn HK
  ihave HK := srvKBF_at k Dl Dn Dn (Or.inr rfl) $$ HK
  unfold srvKBF
  icases HK with (⟨#Hc, HK, %ho⟩ | ⟨Hi, Hb⟩)
  · ihave #Hs := srvKB_sync k
    iunfold kbSyncI at Hs
    imod Hs $$ %Dn %Dn HK with ⟨HK, #Ho⟩
    imodintro
    iframe Ho
    ileft; iframe Hc HK
    ipureintro; exact ho
  · have h0 : ⊢ (⌜bkPreImage Dn ∧ bkPreImage Dn ∧ (Robust.dbLive Dn → Robust.dbLive Dn)⌝ ∨
        (∃ key : SrvOpenKeyT, dghostVar k.γc DFrac.discard (some key)) ∗
          ⌜bkBootData Dn ∧ bkBootData Dn ∧ (Robust.dbLive Dn → Robust.dbLive Dn)⌝) -∗
        ⌜metaIdxOf Dn = W64 0⌝ := by
      iintro (%hp | ⟨-, %hb⟩)
      · ipureintro; exact bkPreImage_metaIdxOf hp.1
      · ipureintro; exact bkBootData_metaIdxOf hb.1
    ihave %h0 := h0 $$ Hb
    imod monoNatLbOwn_0 k.γpf with #Hlb
    imodintro
    isplitl [Hi Hb]
    · iright; iframe Hi Hb
    · iintro !>
      unfold srvOutK
      rw [h0, show uint.nat (W64 0) = 0 by simp]
      iexact Hlb

/-- (M5kb, 2026-12-10) **The image arm's commit certificate**: `srvICK` (the new committed data an image, its index at
least the old committed data's) and liveness carried to it (Go: no commit deletes `meta`, see `srvKBF`). The liveness
half is free once the new data's stored index is not 0 (`srvICKF_of_ne0`). -/
def srvICKF [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dn S : Data) : IProp GF :=
  iprop(srvICK k Dn S ∗ ⌜Robust.dbLive Dn → Robust.dbLive S⌝)

/-- (M5kb) **The certificate's liveness half at a non-zero stored index** (`dbLive_of_metaIdxOf`). -/
theorem srvICKF_of_ne0 [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dn S : Data) (hS : metaIdxOf S ≠ W64 0) :
    srvICK k Dn S ⊢ srvICKF k Dn S := by
  unfold srvICKF
  iintro H
  iframe H
  ipureintro; exact fun _ => dbLive_of_metaIdxOf hS

open Classical in
/-- (M5kb, 2026-12-10) **The payload's step law after the first image** (`kbStepI (srvKBF k) (srvICKF k)`, with `γi`
shot, `srvKBF_shot`'s premise): the image arm moves by `srvKB_step`, its order (`kbOrd`) carried by the certificate's
index bound and liveness (the new pair is `(Dl, Dn)` when `S = Dn`, else `(Dn, S)`). -/
theorem srvKBF_step_img [HeapGS HasLC.hasLC GF] (k : SrvKN GF) :
    ⊢ dghostVar k.γi DFrac.discard true -∗ kbStepI (srvKBF k) (srvICKF k) := by
  iintro #Hs
  unfold kbStepI
  imodintro
  iintro %Dl %Dn %S HK #HI
  unfold srvKBF
  icases HK with (⟨#Hc, HK, %ho⟩ | ⟨Hi, -⟩)
  rotate_left
  · ihave %h := dghostVar_agree k.γi _ _ _ _ $$ Hs Hi
    cases h
  unfold srvICKF
  icases HI with ⟨#HI, %hl⟩
  ihave %hidx : iprop(⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝) $$ []
  · iunfold srvICK at HI
    icases HI with ⟨-, %h, -⟩
    ipureintro; exact h
  ihave #Hst := srvKB_step k
  iunfold kbStepI at Hst
  imod Hst $$ %Dl %Dn %S HK HI with HK
  imodintro
  ileft
  iframe Hc HK
  ipureintro
  by_cases hSn : S = Dn
  · subst hSn; simp only [↓reduceIte]; exact ho
  · simp only [hSn, ↓reduceIte]; exact ⟨hidx, hl⟩

-- (hNS H3, 2026-12-07) `srvDbName` moved down to etcdserver's `SrvKeep.lean` (the first-start contract's law (O1)
-- names it), name and body unchanged.

/-- **The closed backend keep** at generation `L`: the durable file at `k.Dn`, the payload at `(k.Dn, k.Dn)` (hF0e
D1, 2026-12-07: `srvKBF`, until then `srvKB`), the name `db`. -/
def KeepBc (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(fileHoldsMDur k.i0 k.Dn ∗ srvKBF k k.Dn k.Dn ∗ srvDbName k)

/-- **The open backend keep** at generation `L` (K-10: by name): the backend's own crash-mode commit invariant
`cmtInvKc` at the server's payload (the one a backend run in crash mode `.crash k.i0 (srvKBF k) γt` keeps; hF0e
D1, 2026-12-07: `srvKBF`, with a first start's boot window, until then `srvKB`), the
token `γt` of its crashed side held here, a later credit (K-20: the crash handler opens the invariant, whose
content, bbolt's crash record, is not timeless), and the name `db`. (K-17: the mode's certificate predicate `IC`
and its name `gic` existential, as `γ`, `P`, `W`, `Pk`: no server certificate is defined yet.) (d6 (C), 2026-12-08) The
mode's sync output is the payload's, `srvOutK k` (until then existential): what `bSynced` of this backend gives. -/
def KeepB (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(∃ (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → Data → IProp GF) (gic gout γt gq : GName), ⌜γ.db = k.γb⌝ ∗
    cmtInvKc γ P W Pk (srvKBF k) IC (srvOutK k) gic gout γt ∗ inoHold γ.db k.i0 gq k.i0 ∗ token γt ∗ £ 1 ∗
    srvDbName k)

end keeps

section keepBc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **T10's second phase at the backend file `k.i0` durable at `D`** (K-20, out of `memberBackend_law_KeepBc`, for
both backend keeps): from the file at the new generation and the payload at `(D, D)`, under the name `db`'s entry
(`hdb`) and the program's file-system instances (`hfs`): the file under its claim is `fileHolds` at the new
generation's invariants; the image is the payload's at `D`, whose stored index is the image's `i`; the snapshot row
from the WAL's snapshot hook (`srvSnapSd`: saved, or at most the floor `f ≤ i`) and the counter's bound
`c ≤ i + 1`. -/
theorem memberBackend_phase2 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (L L' : GooseLocalGS GF) (V' : Hist) (k : SrvKN GF) (D : Data) (hfs : ∃ c, theFs GF = some c)
    (hdb : V'.now.entry k.J go!"db" = some (.file k.i0)) :
    ⊢ fileHoldsMDur (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 D -∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvKB k D D) -∗
        ∀ (S : RaftState) (σ : StorContents) (l : List LogEntry) (q qc : Qp),
          memberCrash.memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ id k.νk S σ l -∗
          osPathS (L := etcd_dist.atCtx L') k.h.R (config.snapDirOf cfg.DataDir') (DFrac.own q) k.J -∗
          osCallPerm (L := etcd_dist.atCtx L') (callKey k.h.R (config.snapDirOf cfg.DataDir')) qc -∗
          osNames (L := etcd_dist.atCtx L') k.J (.only [go!"db"]) (DFrac.own 1)
            (namesOf V' k.J (.only [go!"db"])) -∗
          osInv (L := etcd_dist.atCtx L') -∗ osSharedInv (L := etcd_dist.atCtx L') k.h.R -∗
          ⌜PathFits (config.backendPathOf cfg.DataDir')⌝ ={⊤}=∗
          ∃ (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership),
            memberCrash.memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ id k.νk S σ l ∗
            memberImageRowsR (hG := ⟨G, etcd_dist.atCtx L'⟩) k cfg.DataDir' σ i A D m := by
  iintro Hf HKB
  iintro %S %σ %l %q %qc Hdo Hp Hc Hnm #Hosi #Hsh' %hfit
  iunfold srvKB at HKB
  icases HKB with ⟨HP, ⟨%c, Hauth, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, -, ⟨%pf, Hpa, %hpf⟩⟩
  iunfold bkPayload at HP
  icases HP with ⟨-, #Himg⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i, %A, %m, #Hi⟩
  iunfold bkImg at Hi
  icases Hi with ⟨#Hlb, %hp, #Hmv, #Hconf, #Hrow⟩
  have hidx : metaIdxOf D = i := metaIdxOf_encMeta (bkImage.bkImgRest_ci hp.2.1)
  rw [hidx] at hc hf hpf
  iunfold memberCrash.memberDurOut at Hdo
  icases Hdo with ⟨Hrs, Hnv, %hdo, Hcert, #Hsd, Hcl⟩
  -- the snapshot row (`snapRowB2`)
  ihave Hrow2 : iprop(monoNatAuthOwn (GF := GF) γf 1 f -∗
      snapRowB2 (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γ cfg.DataDir' σ i k.γd c) $$ []
  · iintro Hfa
    iunfold snapRowB2
    rcases hdo.2.2.2.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
    · ileft; ipureintro
      have : σ.b = 0 := by simp [StorContents.b, hb0]
      omega
    · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
      iunfold walSnapDur at Hsd
      icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
      · rw [hsn] at hn; cases hn
      rw [hsn] at hm'
      cases hm'
      rw [hsd]
      iunfold srvSnapSd at Hj
      icases Hj with (⟨-, #Hsv⟩ | #Hlbf)
      · by_cases hbi : σ.b ≤ uint.nat i
        · ileft; ipureintro; omega
        · iright
          iexists ms.Index'
          isplitr; · ipureintro; omega
          isplitr
          · iapply (show snapSaved (hG := ⟨G, etcd_dist.atCtx L⟩) k.γd ms.Index' ⊢
              snapSaved (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γd ms.Index' from .rfl)
            iexact Hsv
          ileft; ipureintro; omega
      · ihave %hle := monoNatLbOwn_valid γf 1 f (uint.nat ms.Index') $$ Hfa Hlbf
        have hle := hle.2
        ileft; ipureintro; omega
  ispecialize Hrow2 $$ Hfa
  -- the file at the new generation
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  ihave Hfh : backend.fileHolds (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.backendPathOf cfg.DataDir') D
      $$ [Hf Hp Hc Hnm]
  · unfold backend.fileHolds
    rw [backend.onFs_some hfs']
    unfold backend.fileHoldsF
    iexists k.h.R, config.snapDirOf cfg.DataDir', go!"db", DFrac.own q, k.J, qc, namesOf V' k.J (.only [go!"db"])
    isplitr; · ipureintro; exact ⟨bootSnap.backendPathOf_child _, bootSnap.nameOk_db, hfit⟩
    iframe Hosi Hsh' Hp Hc Hnm
    unfold bbolt.nameHolds
    ileft
    iexists k.i0
    ihave Hm := fileHoldsMDur_holds (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 D $$ Hf
    iframe Hm
    ipureintro
    rw [memberCrash.namesOf_only_cur]; exact hdb
  imodintro
  iexists i, A, D, m
  isplitl [Hrs Hnv Hcert Hcl]
  · iunfold memberCrash.memberDurOut
    iframe Hrs Hnv Hcert Hsd Hcl
    ipureintro; exact hdo
  iunfold memberImageRowsR
  isplitr [Hfh Hrow2 Hauth Hpa]
  · iunfold bkImg
    iframe Hlb Hconf
    isplitr; · ipureintro; exact hp
    isplitr
    · icases Hmv with ⟨%u, #Hu⟩
      iexists u
      iapply (mvcc.api.mvccImage_gen G L L' D _ _ u).1
      iexact Hu
    iapply (show confRowW (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ.cl i D m ⊢
      confRowW (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γ.cl i D m from .rfl)
    iexact Hrow
  iframe Hfh
  isplitl [Hrow2 Hauth]
  · iexists c
    iframe Hrow2 Hauth
  · iexists pf
    iframe Hpa
    ipureintro; exact hpf.1

/-- **T10's law at the closed backend keep** (K-5, 2026-12-03; P6's `hBc`, `notes/etcd-crash-t7.md` § "K-4", the
outline). First phase: the name `db`'s crash promise (`nameCrash_crash`) gives the crashed tree's entry, and the
durable file moves to the new generation (`fileHoldsMDur_crash`). Second phase: `memberBackend_phase2` at
`k.Dn`. -/
theorem memberBackend_law_KeepBc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberBackend.law cfg id (KeepBc (G := G)) := by
  intro L L' V' k Q _hQ
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk #Hγi #Hcr Hrest
  iunfold KeepBc at Hk
  icases Hk with ⟨Hf, HKB, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  -- first phase: the crashed tree's entry, the file taken
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, -⟩
  unfold durNamed at hdb
  icases fileHoldsMDur_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
      ⟨k.J, go!"db", hdb⟩ k.Dn $$ Hrest Hf with ⟨Hf, Hrest⟩
  imodintro
  iexists k.i0
  isplitr; · ipureintro; exact hdb
  isplitl [Hrest]; · iexact Hrest
  -- second phase
  ihave HKB := srvKBF_shot k k.Dn k.Dn $$ Hγi HKB
  iapply memberBackend_phase2 cfg id L L' V' k k.Dn hfs hdb $$ Hf HKB

/-- **T10's law at the open backend keep** (K-20, 2026-12-03; P6's `hB`, `notes/etcd-crash-t7.md` § "K-19", the
plan). First phase: the name `db`'s crash promise (`nameCrash_crash`) gives the crashed tree's entry; the keep's
credit opens the backend's commit invariant, whose crashed side the keep's token refutes; the body gives the record
(`dbCrashKeep`, running or stopped before `Close`) or, after the crash-mode `Close`, the durable file (K-20's
`dbFileDurC`), with the payload; the invariant is closed on its crashed side with the token. Then bbolt's crash
(`backend.dbCrash`, under the crash premise `hQ`) or the settled file's (`fileHoldsMDurC_crash`) gives the file at
the new generation at some data `D'` the payload covers. Second phase: `memberBackend_phase2` at `D'`. -/
theorem memberBackend_law_KeepB (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberBackend.law cfg id (KeepB (G := G)) := by
  intro L L' V' k Q hQ
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk #Hγi #Hcr Hrest
  iunfold KeepB at Hk
  icases Hk with ⟨%γ, %P, %W, %Pk, %IC, %gic, %gout, %γt, %gq, %hγ, #Hinv, Htag, Htok, Hlc, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  -- first phase: the crashed tree's entry
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, -⟩
  unfold durNamed at hdb
  -- the body out of the commit invariant, closed on its crashed side
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : Data, dbCrashKeepA γ.db k.i0 Dl Dn ∗ srvKBF k Dl Dn) ∨
      (∃ Dl Dn : Data, dbFileDurCI k.i0 Dn ∗ srvKBF k Dl Dn))) $$ [Htok Htag Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    icases cmtBodyLast_forget _ _ _ _ _ _ Last $$ Hb with Hb
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -⟩ | Hsw |
      ⟨-, -, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe HK
      iapply backend.dbFileDurC_CI _ _ $$ Hfd
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  -- the file at the new generation, at a data the payload covers
  ihave Hfile : iprop(|={⊤}=> ∃ D' : Data, bbolt.fileHoldsMDurC (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 D' ∗ srvKB k D' D' ∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [k.i0] false V')
      $$ [Hbody Hrest]
  · obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
    have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
    subst hSc
    have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
    icases Hbody with (⟨%Dl, %Dn, Hrec, HK⟩ | ⟨%Dl, %Dn, Hfd, HK⟩)
    · rw [hγ]
      icases backend.dbCrashKeepA_R _ _ _ _ $$ Hrec with ⟨%γr, Hrec, -⟩
      imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') γr k.i0
          Dl Dn hQ [] (by simp) V' ⟨k.J, hdb⟩ ⊤ $$ Hrec Hcr Hrest with ⟨%D', %hD', Hf', Hrest⟩
      ihave HK := srvKBF_at k Dl Dn D' hD' $$ HK
      ihave HK := srvKBF_shot k D' D' $$ Hγi HK
      -- (#88 B7) a crash in `init` leaves the empty data, which no image is (`bkImgAny_not_fresh`)
      unfold bbolt.fileHoldsMDurCI
      icases Hf' with (Hf' | ⟨%h0, -⟩)
      · imodintro
        iexists D'
        iframe Hf' Hrest HK
      · iexfalso
        unfold srvKB bkPayload
        icases HK with ⟨⟨#Hi, -⟩, -⟩
        iapply bkImgAny_not_fresh k.γ k.ρo D' (Or.inl h0) $$ Hi
    · -- (#92 landing 2b-3 stage 3a) the file in its crash-left form (the swap's reopen): a crash in `init` leaves
      -- the empty data, which no image is (`bkImgAny_not_fresh`)
      isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
      icases bbolt.fileHoldsMDurCI_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
          ⟨k.J, go!"db", hdb⟩ Dn $$ Hrest Hfd with ⟨Hf', Hrest⟩
      ihave HK := srvKBF_at k Dl Dn Dn (Or.inr rfl) $$ HK
      ihave HK := srvKBF_shot k Dn Dn $$ Hγi HK
      unfold bbolt.fileHoldsMDurCI
      icases Hf' with (Hf' | ⟨%h0, -⟩)
      · imodintro
        iexists Dn
        iframe Hf' Hrest HK
      · iexfalso
        unfold srvKB bkPayload
        icases HK with ⟨⟨#Hi, -⟩, -⟩
        iapply bkImgAny_not_fresh k.γ k.ρo Dn (Or.inl h0) $$ Hi
  imod Hfile with ⟨%D', Hf', HKB, Hrest⟩
  imodintro
  iexists k.i0
  isplitr; · ipureintro; exact hdb
  isplitl [Hrest]; · iexact Hrest
  -- second phase
  ihave Hf' := bbolt.fileHoldsMDurC_dur (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 D' $$ Hf'
  iapply memberBackend_phase2 cfg id L L' V' k D' hfs hdb $$ Hf' HKB

/-- (B4 S24) **The first-phase law at the closed backend keep**: `memberBackend_law_KeepBc`'s first phase, at
`D' = k.Dn`, the name's claim kept. -/
theorem memberBackendF_law_KeepBc : memberBackendF.law (KeepBc (G := G)) := by
  intro L L' V' k Q _hQ
  iintro Hk #Hcr Hrest
  iunfold KeepBc at Hk
  icases Hk with ⟨Hf, HKB, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, Hn⟩
  unfold durNamed at hdb
  icases fileHoldsMDur_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
      ⟨k.J, go!"db", hdb⟩ k.Dn $$ Hrest Hf with ⟨Hf, Hrest⟩
  imodintro
  iexists k.i0, k.Dn
  isplitr; · ipureintro; exact hdb
  iframe Hrest Hsh
  isplitl [Hf]; · ileft; iexact Hf
  iexists DFrac.own (1 : Qp).half, h; iexact Hn

/-- (B4 S24) **The first-phase law at the open backend keep**: `memberBackend_law_KeepB`'s first phase (the commit
invariant opened and closed on its crashed side, bbolt's crash or the settled file's), the name's claim kept. (hF0e
D1, 2026-12-07) bbolt's crash inside `Open`'s `init` (`fileHoldsMDurCI`'s second arm) is left as it is: the payload
`srvKBF` admits the empty data in a first start's boot window. -/
theorem memberBackendF_law_KeepB : memberBackendF.law (KeepB (G := G)) := by
  intro L L' V' k Q hQ
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk #Hcr Hrest
  iunfold KeepB at Hk
  icases Hk with ⟨%γ, %P, %W, %Pk, %IC, %gic, %gout, %γt, %gq, %hγ, #Hinv, Htag, Htok, Hlc, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, Hn⟩
  unfold durNamed at hdb
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : Data, dbCrashKeepA γ.db k.i0 Dl Dn ∗ srvKBF k Dl Dn) ∨
      (∃ Dl Dn : Data, dbFileDurCI k.i0 Dn ∗ srvKBF k Dl Dn))) $$ [Htok Htag Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    icases cmtBodyLast_forget _ _ _ _ _ _ Last $$ Hb with Hb
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -⟩ | Hsw |
      ⟨-, -, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod inoHold_agree γ.db k.i0 gq k.i0 _ i _ inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe HK
      iapply backend.dbFileDurC_CI _ _ $$ Hfd
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  icases Hbody with (⟨%Dl, %Dn, Hrec, -⟩ | ⟨%Dl, %Dn, Hfd, -⟩)
  · rw [hγ]
    icases backend.dbCrashKeepA_R _ _ _ _ $$ Hrec with ⟨%γr, Hrec, -⟩
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') γr k.i0
        Dl Dn hQ [] (by simp) V' ⟨k.J, hdb⟩ ⊤ $$ Hrec Hcr Hrest with ⟨%D', -, Hf', Hrest⟩
    imodintro
    iexists k.i0, D'
    isplitr; · ipureintro; exact hdb
    iframe Hrest Hsh
    isplitl [Hf']
    · -- (hF0e D1) a crash in `init` leaves its bytes at the empty data, which `srvKBF`'s boot window admits
      unfold bbolt.fileHoldsMDurCI
      icases Hf' with (Hf' | Hi)
      · ileft
        iapply bbolt.fileHoldsMDurC_dur (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 D' $$ Hf'
      · iright; iexact Hi
    iexists DFrac.own (1 : Qp).half, h; iexact Hn
  · -- (#92 landing 2b-3 stage 3a) the file in its crash-left form (the swap's reopen)
    isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
        ⟨k.J, go!"db", hdb⟩ Dn $$ Hrest Hfd with ⟨Hf', Hrest⟩
    imodintro
    iexists k.i0, Dn
    isplitr; · ipureintro; exact hdb
    iframe Hrest Hsh
    isplitl [Hf']
    · unfold bbolt.fileHoldsMDurCI
      icases Hf' with (Hf' | Hi)
      · ileft
        iapply bbolt.fileHoldsMDurC_dur (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 Dn $$ Hf'
      · iright; iexact Hi
    iexists DFrac.own (1 : Qp).half, h; iexact Hn

end keepBc

end bkImage
end EtcdGrove
end Perennial
