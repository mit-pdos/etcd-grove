/- Lean-first (no Rocq counterpart).

**The member's data store as the live install sees it** (data-r5 lead 12, 2026-12-13; #92 7666225375 as refined here;
ledger "`SrvStore`: the live install over the store's interface"; I-S, I-B, I-L): `SrvLentAt` (`SnapLiveDefs.lean`) pins
the overlay store (`Tk = srvLiveTkS`, `Rm = dataRmG`, `SrvData`), so the born store's restart mode (`restartDMB`, whose
ticket is `bornRunCode ∗ DataDir ↦□`) cannot meet `SrvLent.memOk`. Here the statement is over one record, `SrvStore`, that
both stores instantiate; the live install's consumers (`ApplyAllSnapCrash`, `applySnapshot.specSnapM (some _)`'s
`srvLiveTaken`, `SnapApplyWalkCrash`) are to be ported onto its fields and its two laws:

* `take.law` (`applyAll`'s live take, `robust/DataLive.lean`'s `dataLiveTake`): the ticket and a saved image `j` above
  the applied index and raft's restart commit give the ticket in flight `Tkn i J j D`, the image's certificate, and
  code's half claim on `<j>.snap.db`;
* `install.law` (`applySnapshot`'s `OpenSnapshotBackend` and after: `dataLive_renM`, `dataLiveRecOpen`, `dataLive_dur`,
  `dataPostRunL` in one): from `Tkn`, the client's payload at the image and the commit obligation `icLaw`, the rename's
  update `Qr`, the new open's file input and mode `bm`, the mode's commit law at the apply protocol's lock, and, from the
  open's output, the ticket back at the new backend's names and inode (`Tk γB is J j`), code's name row for the backend
  path, and the removal facts up to `j` given the WAL's commit receipt `Cb j`.

`icLaw` is the **commit obligation** (codex-1's T3-open alignment, #92 7666253833): the overlay's `srvLentIC.law`, the
born store's `srvLentICB.law` at its `(c, γf, γb, r)`. Defs tier: definitions only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLiveDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 backend

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- (I-S, I-B, I-L) **The member's data store as the live install sees it** (see the module docstring): its data and
snapshot directories, image certificates, index reader, removal facts, the install ticket at a running backend
(`Tk γB i J ai`), the ticket in flight after the live take of the image `j` at its data `D` (`Tkn i J j D`), the
client's payload, the WAL commit receipt its removal facts need (`Cb`), and the commit obligation `icLaw`. -/
structure SrvStore (GF : BundledGFunctors) where
  dd : GoString
  γsd : GName
  img : w64 → Data → IProp GF
  idx : Data → Nat
  Rm : w64 → IProp GF
  Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  Tkn : Fs.Ino → Fs.Ino → w64 → Data → IProp GF
  KB : Data → Data → IProp GF
  Cb : Nat → IProp GF
  icLaw : Cluster → Prop

/-- (I-S, I-L) **The live take** (`dataLiveTake`'s statement over the fields): the ticket at the running backend `(γB, i,
J)` and the image `j` saved in the store's snapshot directory, above the applied index `ai` and raft's restart commit
`c0`, give the ticket in flight at the image's data `Dj`, its certificate, and code's half claim on `<j>.snap.db` (in
the directory `js`, naming the inode `isrc`, the file lent to the store). -/
abbrev SrvStore.take.law (S : SrvStore GF) (c0 : Nat) : Prop :=
  ∀ (γB : BNames) (i J : Fs.Ino) (ai j : w64), uint.nat ai < uint.nat j → c0 < uint.nat j →
    ⊢ £ 1 -∗ S.Tk γB i J ai -∗ snapSaved S.γsd j -∗
      |NC={⊤}=> ∃ (Dj : Data) (js isrc : Fs.Ino), S.Tkn i J j Dj ∗ □ S.img j Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf S.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)

/-- (I-S, I-B, I-L) **The live install** (`OpenSnapshotBackend` and after; see the module docstring), at the cluster `cl`,
the apply names `γ` and phys names `π0` of the walk, the image `j` at its data `D` (live, at or below the client's
index), the old backend's inode `i0` in the directory `J`, the rename's names `γo` and source family `F`: given the
commit obligation, the ticket in flight and the client's payload at the image, an update to the rename's commit `Qr`,
the new open's mode `bm` (crash mode, at every inode), its file input from the durable rename (`newFileM`), the mode's
commit law at the apply protocol's lock (`kbIcM`, `OpenBackend`'s create), and, from the open's output at the new
backend's names `γB` and inode `is`, the ticket back at `(γB, is, J, j)`, code's name row for the backend path at `J`
(`dataBPathQ`'s input) and the removal facts up to `j` given the WAL's receipt at `j`. -/
abbrev SrvStore.install.law (S : SrvStore GF) : Prop :=
  ∀ (cl : Cluster) (γ : ApplyNames) (π0 : ApplyPhys) (P : BParams) (gx : GName) (i0 J : Fs.Ino) (j : w64)
    (D : Data) (γo : DBNames) (F : Fs.Ino → IProp GF) (dsn : GoString),
    S.icLaw cl → Robust.dbLive D → uint.nat j ≤ S.idx D →
    config.backendPathOf S.dd = Fs.child dsn go!"db" →
    ⊢ S.Tkn i0 J j D -∗ S.KB D D -∗
      |==> ∃ (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr : Fs.Ino → IProp GF),
        renStep (snap.snapDBPath (config.snapDirOf S.dd) j) (config.backendPathOf S.dd) γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Fs.Ino, fileAtID (config.backendPathOf S.dd) srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P' : BParams) (W Pk : BNames → IProp GF),
            newFileM (config.backendPathOf S.dd) false D Qc Qo P' W Pk (bm is)) ∗
        □ (∀ (is : Fs.Ino) (γB : BNames),
          kbIcM P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (metaTMR cl (futPhys π0 γB') γB' P))
            ((bm is).at is) γB) ∗
        (∀ (is : Fs.Ino) (γB : BNames),
          storage.openOutM (config.backendPathOf S.dd) γB P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (metaTMR cl (futPhys π0 γB') γB' P))
            false Qo is (bm is) -∗
          £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
            notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ S.Tk γB is J j ∗
            onFs (nameAtFQJ (config.backendPathOf S.dd) srvRowShare is J) ∗
            □ (S.Cb (uint.nat j) -∗ ∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ S.Rm k))

/-- (I-S, I-B) **The mode is the member's data store `S`'s** (the equations of `SrvLentAt` over the store's interface):
the mode's ticket is the store's beside the server's DataDir field (at every backend's names; the field second, as
`restartDMB.TkS` holds it), its removal facts and commit receipt the store's, the raft node's snapshot location for
`nid` the store's snapshot directory, the store's image certificate the server's (`srvImageM`), and its index reader the
meta index. -/
def SrvLentAtEq (Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (Cb : Nat → IProp GF)
    (s : Loc) (γr : ReadNames) (nid : w64) (S : SrvStore GF) : Prop :=
  (∀ (γB : BNames) (i J : Fs.Ino) (a : w64),
    Tk γB i J a = iprop(S.Tk γB i J a ∗ srvCfgFieldAddr s go!"DataDir" ↦□ S.dd)) ∧
  Rm = S.Rm ∧ Cb = S.Cb ∧
  γr.raft.raft.snapLoc nid = some S.γsd ∧
  (∀ (j : w64) (Dj : Data), S.img j Dj = srvImageM γr.raft.raft j Dj) ∧
  (∀ (D' : Data) (m : MetaCI), metaIs D' m → S.idx D' = uint.nat m.1)

/-- (I-S, I-B, I-L) **A lent start's ticket is the member's data store `S`'s** (`SrvLentAt` over the store's interface):
the equations (`SrvLentAtEq`) and the store's two laws at raft's restart commit `c0`. -/
def SrvLentAtS (Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (Cb : Nat → IProp GF)
    (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat) (S : SrvStore GF) : Prop :=
  SrvLentAtEq Tk Rm Cb s γr nid S ∧ SrvStore.take.law S c0 ∧ SrvStore.install.law S

/-- (I-B, I-S, I-L) **The member guarantee's content over the store's interface** (`SrvLent.memOk`'s replacement):
wherever the mode's `Mem` holds, a data store `S` with `SrvLentAtS` at the mode's ticket, removal facts and receipt,
and its commit obligation at the cluster. -/
def SrvLent.memOkS (L : SrvLent GF) : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat), L.Mem s γr nid c0 →
    ∃ S : SrvStore GF, SrvLentAtS L.Tk L.Rm L.Cb s γr nid c0 S ∧ S.icLaw γr.raft.raft.cl

end defs

end EtcdGrove
end Perennial
