/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the pure model the restart, live-install and theorem-A compositions read**,
as an interface record `RsK1` plus its laws (`… .law : Prop`). The K1 helper (`skel/Model/`) owns the pure types and
lemmas; until it delivers them, the compositions are generic over this record and take each lemma as a hypothesis
named here. Each field and law names the developer invariant it formalizes (design §1-§2,
`notes/crash-dev/design.md` on `d4-crashdesign/2026-12-11`) and the Go it reflects (etcd fork `ffcd2bf6`).

The WAL side is already pure and proved in `robust/Abs.lean` (`WalAbs`, `walAbsCrash`), and is used as is.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open go_etcd_io.raft.v3 Perennial.EtcdGrove.Robust

section k1
variable [GooseExts]

/-- **K1's pure vocabulary**, as read by the restart, install and theorem-A compositions.

The data abstract state is `Dat` (K1's `DataAbs` with `db`, `pend`, `snaps`; design §1).

The fields:
- `durIn d D`: `D ∈ db ∪ pend ∪ snaps` (I-B's range).
- `Img D`: design §2's `Img cl D` at the member's cluster (I-B, I-M). The backend image of a committed prefix up to
  `ci D`, modulo compaction, ConfState at `ci`/`ci+1`, and the boot stages at `ci = 0`.
- `ci D`: the stored consistent index (`schema.ReadConsistentIndex`, `bootstrap.go:783`).
- `snapIn d j`: a durable `.snap.db` at index `j` in `snaps` (I-S; `snap.Snapshotter.DBFilePath`, `backend.go:67`).
- `frozenDb d`: the part of `d` a backend open freezes (S2, hSC lead 2026-12-11). `db`/`pend` only; `snaps` stays
  tracked (finding S2-a: rafthttp's `SaveDBFrom` and `Release` change it under an open backend).
- `datCrash`: K1's `dataAbsCrash` (I-B at a crash; the pending commit, or the pending rename, kept or lost).
- `renamed d j`: `OpenSnapshotBackend`'s rename done, its `syncDir` not (`backend.go:71-75`): `pend := snaps[j]`
  (I-S, I-N).
- `installed d j`: after its `syncDir`: `db := snaps[j]`.
- `released d j`: `Release` removed the `.snap.db` files below `j` (`server.go` `applySnapshot` →
  `storage.Release`; I-N).
- `withSnap d j D`: rafthttp's `SaveDBFrom` made `D` durable as `snaps[j]` (I-S).
- `walSnapIdx w`: the index of the newest valid synced WAL snapshot record of `w` (`recoverSnapshot`'s
  `ValidSnapshotEntries` + `newestSnapshotEntry`, `bootstrap.go:515-545`; I-S/I-W), `0` if none.
- `recover w d S`: K1's `recover`, the member's abstract durable state a restart reads (design §1).

The fields are data a realization fixes; the laws below are what K1 proves of them. -/
structure RsK1 where
  Dat : Type
  durIn : Dat → backend.Data → Prop
  Img : backend.Data → Prop
  ci : backend.Data → Nat
  snapIn : Dat → Nat → Prop
  frozenDb : Dat → Option backend.Data × Option backend.Data
  datCrash : Dat → Dat → Prop
  renamed : Dat → Nat → Dat
  installed : Dat → Nat → Dat
  released : Dat → Nat → Dat
  withSnap : Dat → Nat → backend.Data → Dat
  walSnapIdx : WalAbs → Nat
  recover : WalAbs → Dat → RaftState → MemberDur

variable (K : RsK1)

/-- **`DataOk`** (I-B, design §2): every durable backend of `d` (`db ∪ pend ∪ snaps`) is an image of the
committed log. -/
def RsK1.DataOk (d : K.Dat) : Prop := ∀ D, K.durIn d D → K.Img D

/-- **I-S, the pure half** (design §2, `snapAvail`): the WAL's newest valid snapshot `j` is available to the
restart. Either the backend is at or past it (`RecoverSnapshotBackend`'s skip, `backend.go:113-116`), or its
`.snap.db` is durable (the rename, `backend.go:71`). -/
def RsK1.SnapAvail (d : K.Dat) (j : Nat) : Prop :=
  (∃ D, K.durIn d D ∧ (K.frozenDb d).1 = some D ∧ j ≤ K.ci D) ∨ K.snapIn d j

/-! ## The laws (K1 to prove; taken as hypotheses until then) -/

/-- (I-B at a crash) `DataOk` survives `datCrash`. -/
abbrev RsK1.dataOk_crash.law : Prop := ∀ d d', K.DataOk d → K.datCrash d d' → K.DataOk d'

/-- (I-S/I-N, the install's rename, `backend.go:71`) A rename of an available `.snap.db` keeps `DataOk`. -/
abbrev RsK1.dataOk_renamed.law : Prop := ∀ d j, K.DataOk d → K.snapIn d j → K.DataOk (K.renamed d j)

/-- (I-S/I-N, the rename's `syncDir`, `backend.go:75`) The rename made durable keeps `DataOk`. -/
abbrev RsK1.dataOk_installed.law : Prop := ∀ d j, K.DataOk d → K.snapIn d j → K.DataOk (K.installed (K.renamed d j) j)

/-- (I-N, `Release`) Removing `.snap.db` files keeps `DataOk` (the range only shrinks). -/
abbrev RsK1.dataOk_released.law : Prop := ∀ d j, K.DataOk d → K.DataOk (K.released d j)

/-- (I-S, rafthttp's `SaveDBFrom`) A received image that is an `Img` keeps `DataOk`. The image's `Img` is the
sender's certificate: a leader's `.snap.db` at `j` is the image of the committed log at `j` (`kbrev` handoff's
`RecoverSnapshotBackend` fact). -/
abbrev RsK1.dataOk_withSnap.law : Prop := ∀ d j D, K.DataOk d → K.Img D → K.DataOk (K.withSnap d j D)

/-- (I-S, crash) An available snapshot stays available across a data crash (a `.snap.db` is durable once
`snapIn`; a crash keeps `db` or the pending commit, both at least the durable `ci`). -/
abbrev RsK1.snapAvail_crash.law : Prop := ∀ d d' j, K.SnapAvail d j → K.datCrash d d' → K.SnapAvail d' j

/-- (I-S/I-N, `Release`) `Release` at `j0` keeps every available snapshot available, when the backend is at or past
`j0`. It removes only the `.snap.db` files below `j0` (`snap.Snapshotter.ReleaseSnapDBs`), and a `j < j0` stays
available through the backend. `Release` runs in `applySnapshot` after the rename at `j0` and its `syncDir`, and
after the new backend's open (`server.go`, `applySnapshot`). The store's precondition is that the frozen backend's
index is at least `j0`. -/
abbrev RsK1.snapAvail_released.law : Prop :=
  ∀ d j0 j, (∀ D, (K.frozenDb d).1 = some D → j0 ≤ K.ci D) → (∃ D, (K.frozenDb d).1 = some D) →
    K.SnapAvail d j → K.SnapAvail (K.released d j0) j

/-- (I-S, the install's rename) The rename at `j` (`backend.go:71`) keeps every available snapshot available: the
old backend becomes the pending one, and `snaps[j]` is still there until `Release`. -/
abbrev RsK1.snapAvail_renamed.law : Prop :=
  ∀ d j k, K.snapIn d j → K.SnapAvail d k → K.SnapAvail (K.renamed d j) k

/-- (I-S, the rename's `syncDir`) After the rename's `syncDir` (`backend.go:75`), every available snapshot stays
available. `snaps[j]` is now the backend, at index `j`, and every receipted `k` was either `≤` the old backend's
index or a `.snap.db` still present. **The case `k > j` with `k` available only through the old backend's index is
refuted by I-N:** a received snapshot is installed only above the applied index (`applySnapshot`'s panic at
`Index ≤ appliedi`, `server.go:1059-1066`), and the backend's index is at most the applied one. Hence the premise
`∀ D, frozenDb d = some D → ci D ≤ j`. -/
abbrev RsK1.snapAvail_installed_all.law : Prop :=
  ∀ d j k, K.snapIn d j → (∀ D, (K.frozenDb d).1 = some D → K.ci D ≤ j) →
    K.SnapAvail (K.renamed d j) k → K.SnapAvail (K.installed (K.renamed d j) j) k

/-- (I-S, rafthttp's `SaveDBFrom`) A received image keeps every available snapshot available, and makes its own
index available. -/
abbrev RsK1.snapAvail_withSnap.law : Prop :=
  ∀ d j D k, K.SnapAvail d k → K.SnapAvail (K.withSnap d j D) k ∧ K.snapIn (K.withSnap d j D) j

/-- (I-S, the install) After the rename at `j` and its `syncDir`, `j` is available through the backend
(`ci (snaps[j]) = j`: the `.snap.db` at `j` stores consistent index `j`, `kbrev` handoff). -/
abbrev RsK1.snapAvail_installed.law : Prop :=
  ∀ d j, K.snapIn d j → K.SnapAvail (K.installed (K.renamed d j) j) j

/-- (I-CU + I-S + I-B, **the restart at an image**, design §1) At a disk at rest whose newest valid WAL snapshot
is available and whose data is `DataOk`, `recover` is an image whose backend is `Img`. This includes the rename
`RecoverSnapshotBackend` makes (`backend.go:113-121`), the catch-up's `Save`s (`bootstrap.go:782-840`) and the
replay. -/
abbrev RsK1.recover_image.law : Prop :=
  ∀ w d S, w.born → K.DataOk d → K.SnapAvail d (K.walSnapIdx w) →
    ∃ σ D, K.recover w d S = .image ⟨σ, D, S⟩ ∧ K.Img D

/-- (I-CU, **the catch-up's crash prefixes**, `bootstrap.go:816-831`) Every crash of the WAL during the catch-up
leaves an image `recover` reads at the same `S` and data. The catch-up writes `SaveSnapshot(ci)`, then `Save(st)`,
then `Sync`. A crash keeps a synced prefix (`walAbsCrash`). The `SaveSnapshot` record alone is invalid
(`ValidSnapshotEntries`, its index above the saved commit), so the next start repeats the step. `H'` extends `H`
by the catch-up's records. -/
abbrev RsK1.catchUp_prefix.law : Prop :=
  ∀ (md : WalMeta) (H H' : List StorContents) (m : Nat) d w',
    H <+: H' → K.DataOk d → K.SnapAvail d (K.walSnapIdx (.made md H m)) →
    (.made md H m : WalAbs).born →
    walAbsCrash (.made md H' m) w' →
    w'.born ∧ K.SnapAvail d (K.walSnapIdx w')

end k1

end Skel
end EtcdGrove
end Perennial
