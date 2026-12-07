/-
`fdatasync` (bbolt, internal): its one spec (#88, coordinator-E 7449513246, and track i88b: until then
`spec`, its crash-mode create-entry variant `specC` and the atomic cut-clearing `specDCA`; before
7449513246 eight, one per caller: U0b of `notes/bbolt-proof-plan.md` and its successors), logically
atomic outside crash mode, parameterized by its coverage (`SyncCov`). Proof:
`Proof/go_etcd_io/bbolt/fdatasync.lean`; its uses, lemmas over it: `Proof/go_etcd_io/bbolt/Inv/SyncUses.lean`.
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

/-- **`fdatasync(db)`, its one spec** (#88; was `spec`, `specC`, `specDCA`): `syscall.Fdatasync` of the
file's fd, with the writer's share of the file at the crash invariant's value `a` (`bWShare`: `osMeta 1`
outside crash mode) and ranges `R` of the file (`bRanges`), obtained from `P` by an update opened, outside
crash mode, around the sync step only (so they may sit in an invariant); in crash mode the update is a
ghost update (`E = ⊤`: the crash spec's step is not atomic) and the coverage `run`. The ranges are what
the coverage `cv` is given (`bCovOk`) and meet the crash-mode premises (`syncPrem`: they cover every byte
that may not be durable; the value's move from `a` to `a'` keeps durability and the client resource);
they come back durable on success (but with `noBytes`, unchanged). For `xo = some x`, the log's entry `x`
that created the file is committed on success. On success the share at `a'`, its `OsMeta`
`m.syncedBy cv c`, the bytes durable; on an error, which witnesses `¬ FsNoErr` (so never in crash mode:
`bWShare` holds `FsNoErr` there), nothing changed and the error is a `fmtErrorOk` one. Its uses inside
bbolt are lemmas over it (`Proof/go_etcd_io/bbolt/Inv/SyncUses.lean`).

**Scope limit, crash mode** (the premise `p.cs ≠ none → E = ⊤ ∧ cv = .run`): in crash mode the spec is
not logically atomic. The crash-mode syscall spec it rests on (`syscall.Fdatasync.specCrashILARC`) is a
plain triple over the crash invariant `csInvIR`, so the update can only be a ghost update at `⊤`, run
before the call, its closer held across it; and a crash-mode sync always yields `m.synced` (it neither
leaves a cut nor clears one), so the coverage is `run`. No crash-mode caller borrows its ranges from an
invariant (they hold them). Lifting the limit needs an atomic `specCrashILARC` (its update opened inside
the crash invariant's accessor around the step), a change to that spec family. -/
abbrev fdatasync.spec : Prop :=
  ∀ (db f : Loc) (fd : w64) (p : BFile) (a a' : BAbs) (m : OsMeta) (bs : List ByteG) (cv : SyncCov)
    (xo : Option Nat) (dqf dq : DFrac) (E : CoPset) (P : IProp GF) (Q : Bool → IProp GF),
  bNsOk p → ↑osN ⊆ E → (p.cs ≠ none → E = ⊤ ∧ cv = .run) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv (GF := GF) ∗ bCsInv p ∗
      osCreatedAtO (GF := GF) p.ino xo ∗
      db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗ osFd fd dq (dbFd p.ino) ∗
      bWShare p a m bs ∗ P ∗
      (P ={⊤, E}=∗ ∃ R : List (Nat × List ByteG),
        ⌜bCovOk p cv m R ∧ syncPrem (GF := GF) p a a' m bs R⌝ ∗ bRanges p R ∗
        ∀ ok : Bool, bRanges p (if ok = true ∧ cv ≠ .noBytes then rDur R else R) ={E, ⊤}=∗ Q ok) }}
    (App (Val #(functions fdatasync [])) (Val #db))
  {{ (err : GoInterface), RET #err; db.[DB, go!"file"] ↦{dqf} f ∗ fileOwn f fd p.path dq ∗
      osFd fd dq (dbFd p.ino) ∗
      ((⌜err = interface.nil⌝ ∗ Q true ∗ osCommittedO (GF := GF) xo ∗
          ∃ c, bWShare p a' (m.syncedBy cv c) (bs.map (fun x => durB x.1))) ∨
       (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ Q false ∗ bWShare p a m bs)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
