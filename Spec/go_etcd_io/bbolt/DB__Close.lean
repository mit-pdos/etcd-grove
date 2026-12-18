/-
`DB.Close` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof:
`Proof/go_etcd_io/bbolt/DB__Close.lean`. One spec (#88), a case split on the holder (`CloseHold`,
`ApiClose.lean`): the caller, bbolt's crash record (W5: the crash-mode `Close`, which hands the record,
`Spec/go_etcd_io/bbolt/ApiCrash.lean`, over for the durable file), or the closer token alone.
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Spec.go_etcd_io.bbolt.ApiClose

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
/- Every bbolt spec is stated over OsFs's semantics (round 11, D22: the default `osFs_semantics`,
whose `pwrite` within one aligned OS page is all-or-nothing): the binder `∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]` at
the head of each triple (a section variable is dropped from a definition that does not use it),
and in the signature of each vocabulary predicate, so that every statement carries it (checked
with `#check`). -/
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.Close()`, its one spec** (#88, coordinator-E 7449513246; a case split on the holder `hd`
of the other half of the committed data, `CloseHold`, `ApiClose.lean`, as `Open.spec` over
`OpenHold`). The caller holds the closer token (`closeTok`: but at `closed`) (`boltCloser`, from `Open`: so no other thread closes
the database under its owner; Go lets any goroutine close it any number of times) and what the holder
says of the committed data `D` (`closeHold`). `Close` syncs the file first unless the options say `NoSync`
(`db.go:891`; the fork's `f55d3ca`: a commit that failed at `maxBytes` can leave unsynced pages and an announced
size), takes the three
locks and closes the database (every later `Begin` fails). Outcomes: `nil` and what the holder gets
(`closeGot`), or what it says of an error (`closeErr`). By the holder:
- **`caller dur`**: the caller owns all of the committed data (`boltState γ 1 D`, so no transaction is
  live: a read holds a fraction, a writer's commit takes it whole). On `nil` the file of inode `i`
  (`Open`'s, `boltIno`) is given back holding `D`, mappable (`fileHoldsM`: what `Open.spec` takes, so
  the database can be reopened; session S3g: the file never grows past `maxAddr + AllocSize <
  maxMapSize`, since every mapping fits the model's address space). An error witnesses `¬ FsNoErr`:
  some step of the file model failed in a way `NoIoErr`/`NoMapLockErr` exclude (here: an `munmap`,
  `flock` or `close`; or earlier: a remap's `munmap` or `madvise` that leaked a mapping, or a commit's
  write that failed part way, leaving a partial last page), which `Fs.fsNoErr_of` refutes under those
  premises. (Session S3g: under the premises a write fails only at `maxBytes`, page-aligned, so the
  file stays whole pages.) At `dur = true` (R4-A, #88 7467599688) the caller also hands over the synced
  writer right (`boltWr γ true`: no writable transaction since a successful `DB.Sync`), and the file comes
  back with every byte durable, its size settled, no cut, non-empty (`fileHoldsMDurC`): etcd's `defrag`
  closes its `NoSync` copy this way after `tmpdb.Sync()`.
- **`inv nc Q`** (crash mode's `Close`, W5): the closer holds half of the committed data
  (`boltState γ ½ D`), and the other half is in bbolt's crash record `boltCrashRec γ i Dl Dn` (C-I1's
  `dbCrashKeep`), which the caller's invariant keeps and reaches through the atomic update (mask as
  `Tx.Commit`'s). The commit point is where `Close` takes the file out of bbolt's crash invariant (all
  three locks held, no transaction live): the update consumes the record and gives back the file,
  every byte durable, its size settled, no sync cut and its crash sizes known (`fileHoldsMDurC i D`,
  W6: what the crash-mode `Open`, `Open.spec` at `inv`, takes), and `Dn = D`. So a crash before the
  commit point finds the record whole (C-I1's `dbCrash`), one after it the durable file
  (`backend.fileHoldsMDur_crash`). On `nil`, the update's `Q`; an error witnesses `¬ FsNoErr` (the
  update then may not have fired, and the record stays with the caller). Outside crash mode no record
  exists: an opened update's record contradicts the mode, so the spec takes no premise on it. (G1,
  2026-11-28) The update gives the record under a later (`▷ boltCrashRec`): the record holds an
  invariant, so it is not timeless, and a caller keeping it in an invariant of its own (the backend's
  crash commit invariant) could otherwise not give it back on each opening; `Close` needs only the
  record's half and registration, both timeless. **Crash-aware updates** (K-9, `ncAU`): with
  `nc = true` the update opens only given the generation's `notCrashed` (a caller over a crash-aware
  invariant), which `Close` holds at its commit point; `nc = false` is the plain update.
- **`tok`** (session S3f; `Open`'s error exits after the database is built, which close it while
  keeping the client's `boltState`, needed right after): the closer token alone; nothing is said of
  the file or the error (`closeGot`, `closeErr` are `True`).
- **`closed`** (2026-12-18, #92 landing 2a, SpecPlan's `dbClosed` case): in place of the closer token
  (`closeTok`), the database closed already (`dbClosed γ`): `Close` takes the three locks, finds
  `opened` false and returns `nil` (Go's `db.close()` of a closed database, `db.go:797-800`).
Every `Close` gives `dbClosed γ`, on success and on an error alike (`close` runs whatever the sync's
outcome, so the database is closed either way). -/
abbrev DB.Close.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (hd : CloseHold GF) (db : Loc) (γ : BoltName)
    (i : Ino) (D : Data),
  {{ isBolt (GF := GF) db γ ∗ boltIno γ i ∗ closeTok hd γ ∗ closeHold hd γ i D }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; dbClosed γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ closeGot hd i D) ∨ closeErr hd) }}

end spec

end bbolt
end EtcdGrove
end Perennial
