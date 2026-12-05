/-
`fdatasync(db)` during `DB.init` in crash mode (B7, `notes/bbolt-durability-core.md`): internal specs of
`Open`'s crash-mode `DB.init` (`Proof/go_etcd_io/bbolt/DB__initC.lean`), over the writer's share while
`init` runs (`bFileI`, `Inv/BFileInit.lean`); each succeeds (crash mode records `FsNoErr`).

* `fdatasync.specI`: `init`'s first sync, the file four pages; the phase stays `init`.
* `fdatasync.specID`: `init`'s second sync, the file `initImg`'s bytes: the crash invariant's value
  idle at `initC` afterwards, bbolt's shares the idle ones (`bMeta`, `bBytes`).

Proofs: `Proof/go_etcd_io/bbolt/Open/FdatasyncI.lean`.
-/
module

public import Spec.go_etcd_io.bbolt.fdatasync
public import Proof.go_etcd_io.bbolt.Inv.BFileInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`fdatasync(db)`, `init`'s first sync in crash mode** (see the file header). -/
abbrev fdatasync.specI : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (m : OsMeta) (bs : List ByteG) (dqf dq : DFrac),
  p.cs = some c → bNsOk p → m.size = 16384 →
  (∀ b, 8192 ≤ b → b < 16384 → (bs[b]?).map Prod.fst = some (initByte b)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      bFileI p c m bs }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
      osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
      bFileI p c m.synced (bs.map (fun x => durB x.1)) }}

/-- **`fdatasync(db)`, `init`'s second sync in crash mode** (see the file header). -/
abbrev fdatasync.specID : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (c : CsN) (m : OsMeta) (bs : List ByteG) (dqf dq : DFrac),
  p.cs = some c → bNsOk p → m.size = 16384 →
  (∀ b < 16384, (bs[b]?).map Prod.fst = some (initByte b)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      bFileI p c m bs }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
      osFd fd dq (dbFd p.ino) ∗ ⌜err = interface.nil⌝ ∗
      bMeta p initC [] m.synced ∗ bBytes p 0 (DFrac.own 1) (bs.map (fun x => durB x.1)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
