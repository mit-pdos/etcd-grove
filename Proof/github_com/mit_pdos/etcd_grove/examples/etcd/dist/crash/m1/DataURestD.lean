/- Lean-first (no Rocq counterpart).

**The data directory at rest, born or not: `RestD` of theorem A** (K3 rows D8-D10, D13-D14; milestone 2, E #92 option
(a): received snapshots included). The shared interface with raftcrash's `restTransferD` (coordinator, 2026-12-11):

* `RestDB c img L d` (I-B, I-S, I-F; a **born** member's data directory at rest in generation `L`): no pending data
  and no rename in flight; the data root's rights (`dataRootU`), the durable spine `dd/member/snap` with the first
  start's probes (`dataLeftNamesU`: only `.touch` besides the spine is ever written there, `fileutil.go:36-45`,
  `bootstrap.go:63-69`), the name `db` at a settled bolt file holding `d.db` (`bbolt.fileHoldsMDurCI`: what a crash leaves of a
  backend, closed or open, `tx.go:615-624`, `backend.dbCrash`; what the crash-mode `Open` takes), the snapshot directory raw (`snapCrash.snapDirRawM`) whose **durably
  named** files include the received images `d.snaps`, each up to `eqD` (I-S; the store's `eqD` is K1's
  `dataOfR` equality, ledger 2026-12-11 "D10 Q2"; a file linked but not yet synced, `snap/db.go:60-80`,
  may be left beside them, an image too: `fileOldG`'s certificate `img`; an index saved whose file is gone at most the
  stored index, `bornRmD`), and the request-id prefix's invariant
  (`idPfxInv`, decision R1).
* **`eqD` must be determined by the image certificate** (I-S, I-B; coordinator 2026-12-12, for the born store's
  crash law, `dataStoreB_crashCore`'s `hDet` in `m1/DataBornCrash.lean`): two data certified by `img L k` at one index
  `k` are `eqD`. For `eqD` the `dataOfR` equality (`MapsR.lean`), field by field: `metaIdx` agrees (the certificate's
  `consistent_index` is `k`); `bkPreImageU` is false of both (the meta bucket holds the index); `kvOfData` agrees,
  since two `srvRLogLb` of the same length are one list (`srvRLogLb_prefix`, `mono_list_lb_valid`) and the image's
  other names are pinned by `srvImage(On)`, then `kvImgIn_det`; and `confOf`. **Caveat (Conf):** `confOf` agrees only
  because `Conf` is `Unit` (`memberDataNU`). Once `Conf` is real, `confOf D` must be read off the image's rest
  buckets, the membership the certificate pins, or `hDet` is false (two images of one index with different
  `confOf`).
* `RestDR c img L d := RestDU c img L d ∨ RestDB c img L d`: theorem A's `RestD`. The first arm is milestone 1's
  (`DataURest.lean`, a member not born: no received image, every backend a boot stage), unchanged.
* `RestDR_of_U`: milestone 1's `RestD` is the extended one's first arm. **At boot-only the extended `RestD` reduces to
  milestone 1's**: the boot-only realization keeps `RestDU` (no `Save`, so no member is born), and the extended
  `restTransferD` is the disjunction of milestone 1's (raftcrash's, over `RestDU`) and the born arm's
  (`restTransferD_split`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DbCert

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The removal facts of a born data directory's snapshot files** (I-S; ledger 2026-12-12, "`RestDB`'s removal
facts"): an index saved whose `.snap.db` is gone is at most the stored index of `db`: `ReleaseSnapDBs` removes
`<k>.snap.db` only at `k <` a snapshot index the durable `db` reached (`snap/snapshotter.go:62`; `server.go:2166`
before `:2188`, and `:1150` after `OpenSnapshotBackend`'s synced rename, `storage/backend.go:70-76`). Pure: a crash
keeps it with `d.db`. -/
def bornRmD [GooseExts] {GF : BundledGFunctors} (d : DA) (k : w64) : IProp GF :=
  iprop(⌜∀ D : backend.Data, d.db = some D → uint.nat k ≤ uint.nat (metaIdx D)⌝)

instance bornRmD_persistent [GooseExts] {GF : BundledGFunctors} (d : DA) (k : w64) :
    Persistent (bornRmD (GF := GF) d k) := by
  unfold bornRmD; infer_instance

/-- **A born member's data directory at rest in generation `L`** (I-B, I-S, I-F; see the module docstring). The WAL is
outside the data region (the root `c.rw`), so `member` holds only `.touch` and `snap` (`dataLeftNamesU`): the deployment
sets `DataDir = DataBase/<name>.etcd` and `DedicatedWALDir = WALBase/<name>.etcd/wal`
(`examples/etcd/dist/server/server.go:157-158`; `etcdstart` the same). -/
def RestDB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ namesSettled jd hd ∧ namesSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
        d.db = some D ∧ hs.cur !! go!"db" = some (.file i) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∧
        ∀ k : w64, E !! k ≠ none → M !! k ≠ none → d.snaps !! uint.nat k ≠ none⌝ ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ bbolt.fileHoldsMDurCI i D ∗ dbCertS c.γ r D ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) (bornRmD d) M E ∗
      dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- **Theorem A's `RestD`** (I-B, I-S, I-F): milestone 1's (not born) or a born member's. -/
def RestDR (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  iprop(RestDU c img L d ∨ RestDB c img eqD r L d)

/-- Milestone 1's `RestD` is the extended one's first arm. -/
theorem RestDR_of_U (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat)
    (L : GooseLocalGS GF) (d : DA) : RestDU (G := G) c img L d ⊢ RestDR c img eqD r L d := by
  iintro H; iunfold RestDR; ileft; iexact H

/-- **The extended transfer is the disjunction of milestone 1's and the born arm's** (the boot-only reduction):
whatever the crash's resources `X` (raftcrash's `CrD … ∗ crashed ∗ idIssueCrashStart …`), a transfer of `RestDU`
(milestone 1's, raftcrash's at boot-only) and one of `RestDB` give a transfer of `RestDR`. -/
theorem restTransferD_split (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat)
    (L0 L' : GooseLocalGS GF) (d : DA) (X : IProp GF)
    (hU : ⊢ RestDU (G := G) c img L0 d -∗ X ={⊤}=∗ RestDU c img L' d)
    (hB : ⊢ RestDB (G := G) c img eqD r L0 d -∗ X ={⊤}=∗ RestDR c img eqD r L' d) :
    ⊢ RestDR (G := G) c img eqD r L0 d -∗ X ={⊤}=∗ RestDR c img eqD r L' d := by
  iintro H HX
  iunfold RestDR at H
  icases H with (H | H)
  · imod hU $$ H HX with H
    iapply RestDR_of_U; iexact H
  · iapply hB $$ H HX

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
