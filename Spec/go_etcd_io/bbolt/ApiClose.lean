/-
**The vocabulary of `DB.Close.spec`** (#88, approved by coordinator-E, #88 7449513246): who holds the
other half of the committed data while `Close` runs (`CloseHold`), and what `Close` takes and gives by
the holder. The one `DB.Close.spec` (`Spec/go_etcd_io/bbolt/DB__Close.lean`) is a case split on the
holder, as `Open.spec` over `OpenHold` (`ApiOpen.lean`).
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.go_etcd_io.bbolt.ApiCrash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

/-- **Who holds the other half of the committed data while `Close` runs** (`DB.Close.spec`'s case
split on the input).
- `caller dur`: the caller alone (all of `boltState`); the file comes back as `fileHoldsM`, or, at
  `dur = true`, with the synced writer right (`boltWr γ 1 true`, `DB.Sync`) handed over, as `fileHoldsMDurC`
  (every byte durable, the size settled; R4-A, #88 7467599688, 7467886194).
- `inv nc Q`: bbolt's crash record, in the caller's invariant, reached through the update; the
  commit point hands the record over for the durable file and gives `Q`.
- `tok`: the caller closes with the closer token alone and keeps its `boltState` (`Open`'s error
  exits, which need it right after); nothing is said of the file or the error.
- `closed` (2026-12-18, #92 landing 2a): the database is closed already (`dbClosed`, which every `Close`
  gives): `Close` returns `nil` and changes nothing (`finishDefrag`'s `cleanupTmpDB` after `tmpdb.Close()`). -/
inductive CloseHold (GF : BundledGFunctors) where
  | caller (dur : Bool)
  | inv (nc : Bool) (Q : IProp GF)
  | tok
  | closed

section vocab
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **What says the database is not closed by anyone else, by the holder**: the closer token (`caller`,
`inv`, `tok`), or that it is closed already (`closed`: `dbClosed`). -/
abbrev closeTok (hd : CloseHold GF) (γ : BoltName) : IProp GF :=
  match hd with
  | .closed => dbClosed γ
  | _ => boltCloser γ

/-- What `Close` takes of the committed data, by the holder: all of it, and at `dur = true` the synced
writer right (`caller dur`); half, the other
half in bbolt's crash record, which the update (`ncAU`, crash-aware with `nc`) opens and consumes for
the durable file (`inv`); nothing (`tok`). -/
def closeHold (hd : CloseHold GF) (γ : BoltName) (i : Ino) (D : Data) : IProp GF :=
  match hd with
  | .caller dur => iprop(boltState γ 1 D ∗ if dur then boltWr γ 1 true else emp)
  | .inv nc Q => iprop(boltState γ (1 : Qp).half D ∗
      ncAU nc (fun Q' => iprop(AU <{ ∃∃ (Dl Dn : Data), ▷ boltCrashRec γ i Dl Dn }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜Dn = D⌝ ∗ fileHoldsMDurC i D, COMM Q' }>)) Q)
  | .tok => iprop(emp)
  | .closed => iprop(emp)

/-- What a successful `Close` gives, by the holder: the file `i` holding `D`, mappable (`caller false`), and
every byte durable, the size settled, no cut, non-empty (`caller true`: `fileHoldsMDurC`);
the update's `Q` (`inv`); nothing (`tok`). -/
def closeGot (hd : CloseHold GF) (i : Ino) (D : Data) : IProp GF :=
  match hd with
  | .caller dur => if dur then fileHoldsMDurC i D else fileHoldsM i D
  | .inv _ Q => Q
  | .tok => iprop(True)
  | .closed => iprop(True)

/-- What a failed `Close` says, by the holder: the file system can fail (`¬ FsNoErr`) for `caller`
and `inv`; nothing for `tok`; a closed database's `Close` does not fail (`closed`). -/
def closeErr (hd : CloseHold GF) : IProp GF :=
  match hd with
  | .tok => iprop(True)
  | .closed => iprop(False)
  | _ => iprop(⌜¬ FsNoErr⌝)

end vocab

end bbolt
end EtcdGrove
end Perennial
