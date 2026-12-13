/- Lean-first (no Rocq counterpart).

**The data directory at rest, born or not: `RestD` of theorem A** (K3 rows D8-D10, D13-D14; milestone 2, E #92 option
(a): received snapshots included). The shared interface with raftcrash's `restTransferD` (coordinator, 2026-12-11):

* `RestDBR c img eqD r Rm L d` (I-B, I-S, I-F; a **born** member's data directory at rest in generation `L`, its removal
  row `Rm` a parameter: `RestDB … w …` of `DataURestW.lean` is it at the removal law `rmLawW w d` beside the WAL `w`,
  the born store's body at the live form `rmLiveB`, coordinator 2026-12-12 option (A)): no pending data
  and no rename in flight; the data root's rights (`dataRootU`), the durable spine `dd/member/snap` with the first
  start's probes (`dataLeftNamesU`: only `.touch` besides the spine is ever written there, `fileutil.go:36-45`,
  `bootstrap.go:63-69`), the name `db` at a settled bolt file holding `d.db` (`bbolt.fileHoldsMDurCI`: what a crash leaves of a
  backend, closed or open, `tx.go:615-624`, `backend.dbCrash`; what the crash-mode `Open` takes), the snapshot directory raw (`snapCrash.snapDirRawM`) whose **durably
  named** files include the received images `d.snaps`, each up to `eqD` (I-S; the store's `eqD` is K1's
  `dataOf` equality, ledger 2026-12-11 "D10 Q2" and 2026-12-12 "R1 (B1/B8 amendment)"; a file linked but not yet synced, `snap/db.go:60-80`,
  may be left beside them, an image too: `fileOldG`'s certificate `img`; an index saved whose file is gone meets `Rm`),
  and the request-id prefix's invariant
  (`idPfxInv`, decision R1).
* **`eqD` must be determined by the image certificate** (I-S, I-B; coordinator 2026-12-12, for the born store's
  crash law, `dataStoreB_crashCore`'s `hDet` in `m1/DataBornCrash.lean`): two data certified by `img L k` at one index
  `k` are `eqD`. For `eqD` the `dataOf` equality (R1: K1's structural view, `skelP`): `metaIdx` agrees (the
  certificate's `consistent_index` is `k`) and `bkPreImageU` is false of both (the `auth` bucket holds the revision
  key): `srvImageM_dataOf_det` (`skel/DataStoreKB.lean`), at every `k`, with no claim on the bytes. What a restart
  reads of the file beyond them (members, removed ids, version, key-value) is the certificate's, applied at recovery.
* `RestDR` (milestone 1's `RestDU` or a born member's `RestDB`), with `RestDR_of_U` and `restTransferD_split`, moved to
  `DataURestW.lean` with `RestDB` (it takes the WAL `w`).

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

section probe
variable [GooseExts]

/-- (I-F; Data/K1 lead 17, ledger 4261ef42fb2) **A directory's claim settled but for its probe name**: every crash of
the history `h`, whatever entries it keeps, leaves every name but `.touch` as it is now, and `.touch` absent or a
regular file (`touchP`). A probe (`IsDirWriteable`: `WriteFile` then `Remove` of `.touch`, never fsynced) logs entries
on `.touch` that no later sync commits, so the claim of a directory the store probes is not `namesSettled`; the crash
reads only `.touch`'s kind (`touch_crash`). Kept by every probe step (`probeSettled_step`, `DataBornProbe.lean`). -/
def probeSettled (j : Ino) (h : NamesH) : Prop :=
  ∀ K : Nat → Prop, (∀ b, b ≠ go!".touch" → h.valAfter j K b = h.cur !! b) ∧ touchP (h.valAfter j K)

theorem probeSettled_of_settled {j : Ino} {h : NamesH} (hs : namesSettled j h) (ht : touchP (fun b => h.cur !! b)) :
    probeSettled j h := fun K => ⟨fun b _ => hs K b, by
  have e : h.valAfter j K = fun b => h.cur !! b := funext (hs K)
  rw [e]; exact ht⟩

end probe

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A born member's data directory at rest in generation `L`, at the removal row `Rm`** (I-B, I-S, I-F; see the module
docstring: `Rm k` holds of an index `k` saved whose `.snap.db` is gone; `RestDB`, `DataURestW.lean`, is this at
`rmLawW w d`). The WAL is
outside the data region (the root `c.rw`), so `member` holds only `.touch` and `snap` (`dataLeftNamesU`): the deployment
sets `DataDir = DataBase/<name>.etcd` and `DedicatedWALDir = WALBase/<name>.etcd/wal`
(`examples/etcd/dist/server/server.go:157-158`; `etcdstart` the same). -/
def RestDBR (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ probeSettled jd hd ∧ probeSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
        d.db = some D ∧ hs.cur !! go!"db" = some (.file i) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D')⌝ ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ bbolt.fileHoldsMDurCI i D ∗ dbCertS c.γ r D ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E ∗
      dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- (I-B, I-S, I-F; Data/K1 P2, 2026-12-12) **`RestDBR` with its data's image row at the boot-window guard `o`**
(`dbCertP`; `RestDBR` is the strict instance, `restDBR_RP`): what a born store's running backend leaves beside the WAL
`w'`, at `o = noRecord w'` (the commit owner's stage share decides, `kbStageB_atLaw`). -/
def RestDBRP (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i : Ino) (hd hm hs : NamesH) (D : backend.Data) (M : GMap w64 backend.Data)
        (E : GMap w64 Unit),
      ⌜(c.dd, jd) ∈ R ∧ probeSettled jd hd ∧ probeSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
        d.db = some D ∧ hs.cur !! go!"db" = some (.file i) ∧
        (∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
          ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D')⌝ ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ bbolt.fileHoldsMDurCI i D ∗ dbCertP c.γ o r D ∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (img L) Rm M E ∗
      dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- The strict row is the row at any guard. -/
theorem restDBR_RP (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat) (Rm : w64 → IProp GF) (L : GooseLocalGS GF)
    (d : DA) : RestDBR c img eqD r Rm L d ⊢ RestDBRP c img eqD o r Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBR at H
  icases H with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, H1, H2, H3, Hcd, Htd, Hcm, Htm,
    Hsc, Hdbn, Hf, #Hdc, Hraw, Hroot⟩, Hid⟩
  iunfold RestDBRP
  iframe Hid
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hf Hraw Hroot
  isplitr; · ipureintro; exact hf
  iapply dbCertP_mono c.γ (o := False) (fun h => h.elim) r D
  iapply (dbCertP_false c.γ (o := False) id r D).2
  iexact Hdc

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
