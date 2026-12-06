/-
`fdatasync` (bbolt, internal): its one spec (#88, coordinator-E 7449513246; until then eight, one per
caller: U0b of `notes/bbolt-proof-plan.md` and its successors). Proof: `Proof/go_etcd_io/bbolt/fdatasync.lean`;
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

end spec

end bbolt
end EtcdGrove
end Perennial
