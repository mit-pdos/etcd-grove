/-
`fdatasync` (bbolt, internal): its one spec (#88, coordinator-E 7449513246; until then eight, one per
caller: U0b of `notes/bbolt-proof-plan.md` and its successors), and its crash-mode variant that also
commits the file's create entry, `fdatasync.specC` (#88 ask 2, `Open`'s sync). Proof: `Proof/go_etcd_io/bbolt/fdatasync.lean`;
its uses, lemmas over it: `Proof/go_etcd_io/bbolt/Inv/SyncUses.lean`.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Inv.BFileCommit
public import Proof.go_etcd_io.bbolt.Inv.BFilePoison
public import Proof.go_etcd_io.bbolt.Inv.BFileSync
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`fdatasync(db)`, its one spec** (#88, coordinator-E 7449513246; `syscall.Fdatasync` of the
file's fd): the writer's share of the file at the crash invariant's value `a` (`bWShare`: `osMeta 1`
outside crash mode) and the ranges `R` of the file it holds (`bRanges`), under the crash-mode premises
(`syncPrem`: the ranges cover every byte that may not be durable; the value's move from `a` to `a'`
keeps durability and the client resource). On success the share at `a'` (the bytes durable), the
ranges with the same values, the size and mappings kept, and, in crash mode or when `R` is one run
covering every byte that may not be durable (`plainCov`), the `OsMeta` synced and the ranges durable;
on an error, which witnesses `¬ FsNoErr` (so never in crash mode: `bWShare` holds `FsNoErr` there),
nothing changed and the error is a `fmtErrorOk` one. Its uses inside bbolt are lemmas over it
(`Proof/go_etcd_io/bbolt/Inv/SyncUses.lean`). -/
abbrev fdatasync.spec : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (a a' : BAbs) (m : OsMeta) (bs : List ByteG)
    (R : List (Nat × List ByteG)) (dqf dq : DFrac),
  bNsOk p → syncPrem (GF := GF) p a a' m bs R →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      bWShare p a m bs ∗ bRanges p R }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
      osFd fd dq (dbFd p.ino) ∗
      ((⌜err = interface.nil⌝ ∗ ∃ (m' : OsMeta) (R' : List (Nat × List ByteG)),
          bWShare p a' m' (bs.map (fun x => durB x.1)) ∗ bRanges p R' ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ RSame R R' ∧
            (p.cs ≠ none ∨ plainCov R m → m' = m.synced ∧ R' = rDur R)⌝) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bWShare p a m bs ∗ bRanges p R)) }}

/-- **`fdatasync.spec` in crash mode, committing the file's create entry** (#88 ask 2; `Open`'s sync):
with `osCreatedAtO p.ino xo` (for `xo = some x`, the log's entry `x` created the file), on success also
`osCommittedO xo` (the entry committed: `syscall.Fdatasync`'s `Fsync` commits the creation of the file
it syncs, `commitCreated`, so a crash keeps the name). -/
abbrev fdatasync.specC : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (a a' : BAbs) (m : OsMeta) (bs : List ByteG)
    (R : List (Nat × List ByteG)) (dqf dq : DFrac) (xo : Option Nat),
  p.cs ≠ none → bNsOk p → syncPrem (GF := GF) p a a' m bs R →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      osCreatedAtO (GF := GF) p.ino xo ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      bWShare p a m bs ∗ bRanges p R }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
      osFd fd dq (dbFd p.ino) ∗
      ((⌜err = interface.nil⌝ ∗ ∃ (m' : OsMeta) (R' : List (Nat × List ByteG)),
          bWShare p a' m' (bs.map (fun x => durB x.1)) ∗ bRanges p R' ∗ osCommittedO (GF := GF) xo ∗
          ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ RSame R R' ∧
            (p.cs ≠ none ∨ plainCov R m → m' = m.synced ∧ R' = rDur R)⌝) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ bWShare p a m bs ∗ bRanges p R)) }}

/-- **`fdatasync(db)` clearing the cut, outside crash mode, its bytes taken atomically** (R4-A, #88 7469094909,
coordinator-E; `DB.Sync`): `syscall.Fdatasync.specDCA` on the database's file: every byte of the file obtained from
`P` by an update opened around the sync step only, given back durable on success; the `OsMeta` synced with no cut,
or, on an error (which witnesses `¬ FsNoErr`), unchanged and the error a `fmtErrorOk` one. -/
abbrev fdatasync.specDCA : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (m : OsMeta) (dqf dq : DFrac) (E : CoPset) (P : IProp GF) (Q : Bool → IProp GF),
  p.cs = none → ↑osN ⊆ E →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      osMeta p.ino (DFrac.own 1) m ∗ P ∗
      (P ={⊤, E}=∗ ∃ xs : List ByteG, ⌜xs.length = m.size⌝ ∗ osBytes p.ino 0 (DFrac.own 1) xs ∗
        ∀ ok : Bool, osBytes p.ino 0 (DFrac.own 1) (if ok then xs.map (fun x => durB x.1) else xs) ={E, ⊤}=∗ Q ok) }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      ((⌜err = interface.nil⌝ ∗ Q true ∗ osMeta p.ino (DFrac.own 1) { m.synced with cut := none }) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ Q false ∗ osMeta p.ino (DFrac.own 1) m)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
