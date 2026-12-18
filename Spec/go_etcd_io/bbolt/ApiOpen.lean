/-
**The vocabulary of `Open.spec`** (#88 B7′, approved by coordinator-E, #88 7447663077): who holds the
database's file while `Open` runs (`OpenHold`), and what `Open` takes and gives by the holder. The one
`Open.spec` (`Spec/go_etcd_io/bbolt/Open.lean`) is a case split on the holder; the post follows from it.
-/
module

public import Spec.go_etcd_io.bbolt.ApiS
public import Spec.go_etcd_io.bbolt.Options
public import Spec.os.OpenFileS
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.go_etcd_io.bbolt.ApiCrash
public import GooseLang.Ext.Fs.TreeCommit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

/-- The outer mask of `Open`'s atomic update (the holder `inv`): `⊤` less the database's namespace `N`
and OsFs's (`osN`, `osShN`: `os.OpenFile`'s update, which takes the claim on the name from this one,
has them out of its mask). -/
abbrev boltAuMaskC (N : Namespace) : CoPset := (((⊤ : CoPset) \ ↑N) \ ↑osN) \ ↑osShN

/-- **Who holds the database's file while `Open` runs** (`Open.spec`'s case split on the input).
- `caller sy`: the caller alone, with the whole claim on the name and the file (`nameHolds`); the
  options' sync index `sy`.
- `inv Nb qo r Q`: the caller's crash invariant, through `Open`'s atomic update (an `osAUnc`, B4-R (C1′)): the invariant's share
  `r` of the claim on the names `Nb` (holding the name: `openPrem`; hNS H7, N4 option A, `.only [b]` before) and the file as a crash leaves it (`openFileC`) are the update's; the
  caller holds `qo` of the claim outside it (`osCrOwn`: a share `q`, `q + r = 1`, or none, `r = 1`,
  when the name already holds a file: `osCrSplit`); the update's commit gives `Q γ i`.
- (#92 landing 2a-bis) `file sy tf fd i`: the caller, who has opened the file `i` itself (the `*os.File` `tf` at the
  descriptor `fd`, read-write), and whose options' `OpenFile` returns it (etcd's `createDefragTmpDB`: `os.CreateTemp`'s
  file); the options' sync index `sy`. -/
inductive OpenHold (GF : BundledGFunctors) where
  | caller (sy : Bool)
  | inv (Nb : NameSet) (qo : Option Qp) (r : Qp) (Q : BoltName → Ino → IProp GF)
  | file (sy : Bool) (tf : Loc) (fd : w64) (i : Ino)

section file
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The file the crash-mode `Open` takes, by the name's entry** (B7): the file `i` the name holds,
as a crash leaves it (`fileHoldsMDurCI`: a settled database, or a partly initialized one at the empty
data); nothing when the name is absent, and the data empty. -/
def openFileC (h : NamesH) (b : GoString) (D : Data) : IProp GF :=
  match h.cur !! b with
  | some (.file i) => fileHoldsMDurCI i D
  | _ => iprop(⌜D = ∅⌝)

end file

section vocab
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `Open`'s premises by the holder: none for the caller; for the crash invariant, the file system
does not fail (its records live under `onFs`), the claim's names `Nb` hold `b` (hNS H7, N4 option A), `b` is no
directory, and the claim's split (`osCrSplit`); (#92 2a-bis) for the caller's own file, `b` names it and its
descriptor is valid. -/
def openPrem (hd : OpenHold GF) (h : NamesH) (b : GoString) : Prop :=
  match hd with
  | .caller _ => True
  | .inv Nb qo r _ => FsNoErr ∧ Nb.Mem b ∧ (∀ J, h.cur !! b ≠ some (.dir J)) ∧ osCrSplit h b qo r
  | .file _ _ fd i => h.cur !! b = some (.file i) ∧ 0 ≤ fd.toInt

/-- (#92 2a-bis) **An `OpenFile` that returns the caller's file** `tf` (persistent): called with any path, flags and
mode, it returns `(tf, nil)` and does nothing else (etcd's `createDefragTmpDB`'s closure). -/
def ofRet (f : GoFunc) (tf : Loc) : IProp GF :=
  iprop(□ (∀ (p : GoString) (fl : w64) (m : w32),
    {{ True }} (App (App (App (Val #f) (Val #p)) (Val #fl)) (Val #m))
    {{ RET (PairV #tf #interface.nil); True }}))

instance ofRet_persistent (f : GoFunc) (tf : Loc) : Persistent (ofRet (GF := GF) f tf) := by
  unfold ofRet; infer_instance

/-- `Open`'s options by the holder: the caller's `optsAtNoErrS` at its sync index; the crash
invariant's, options that sync (`optsAtSyncs`). -/
def openOpts (hd : OpenHold GF) (opts : Loc) (dq : DFrac) (o : OptsM) : IProp GF :=
  match hd with
  | .caller sy => optsAtNoErrS opts dq o sy
  | .inv _ _ _ _ => optsAtSyncs opts dq o
  -- (#92 2a-bis) the options hold `o`'s fields but `OpenFile`, which is not nil and returns the caller's file
  | .file sy tf _ _ => iprop(∃ v : go_etcd_io.bbolt.Options, opts ↦{dq} v ∗
      ⌜optsVal v { o with openFile := v.OpenFile' } ∧ optsNoErr v ∧
        (sy = true → v.NoSync' = false ∧ v.NoGrowSync' = false) ∧ v.OpenFile' ≠ func.nil⌝ ∗ ofRet v.OpenFile' tf)

/-- **What `Open` takes of the name and the file, by the holder**: the caller's whole claim and the
file (`nameHolds`), or a directory at the name (then `Open` fails: R7), or a path `d/b` that does not fit
(`¬ PathFits`: then `Open` fails too, `os.OpenFile` failing with no effect; #88 option (e)); or the caller's part of the claim (`osCrOwn`) and the atomic update over the
invariant's share `r` of it and the file as a crash leaves it (`openFileC`), at `boltAuMaskC N`,
committed (by `Open`'s first use of an existing file, or by `os.OpenFile`'s create of an absent one)
with the database's crash record at `(D, D)` and the invariant's share of the claim as the outcome
`oc` left it (the outcome `(γ, oc, i)`). (B4-R (C1′), folded into B7′'s spec 2026-12-06) The update is an
`osAUnc` (`Proof/os/SharedAu.lean`): each opening receives the generation's `notCrashed` and gives it back at
once, so that the caller's update can open an invariant whose crash branch only `notCrashed` excludes (the
restart's lent rows, `srvFilesLent`); `Open` opens it at each of `os.OpenFile`'s attempts
(`os.OpenFile.specCreateSnc`) and at the commit. -/
def openHold (hd : OpenHold GF) (N : Namespace) (d : GoString) (j : Ino) (b : GoString) (h : NamesH)
    (D : Data) : IProp GF :=
  match hd with
  | .caller _ => iprop(osNames j (.only [b]) (DFrac.own 1) h ∗
      (nameHolds h b D ∨ ⌜∃ J, h.cur !! b = some (.dir J)⌝ ∨ ⌜¬ PathFits (child d b)⌝))
  | .inv Nb qo r Q => iprop(osCrOwn j Nb b h qo ∗
      osAUnc iprop(osNames j Nb (DFrac.own r) h ∗ openFileC h b D)
        (fun x : BoltName × Option (Nat × Nat × Ino) × Ino => iprop(⌜x.1.ns = N ∧ crIno b h x.2.1 x.2.2⌝ ∗
          boltCrashRec x.1 x.2.2 D D ∗ crOut j Nb b h (DFrac.own r) x.2.1))
        (fun x => Q x.1 x.2.2) (boltAuMaskC N))
  -- (#92 2a-bis) the caller's open file, read-write, a mappable database (`fileHoldsM`)
  | .file _ tf fd i => iprop(os.ownFile tf fd (child d b) (DFrac.own 1) ∗
      osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗ fileHoldsM i D)

/-- **The path fits, on `Open`'s success, at the caller's holder** (#88 option (e)): `PathFits p` at
`caller` (`Open` does not succeed at a path that does not fit), nothing at `inv`. -/
def openFits (hd : OpenHold GF) (p : GoString) : Prop :=
  match hd with
  | .caller _ => PathFits p
  | .inv _ _ _ _ => True
  | .file _ _ _ _ => True

/-- **The caller's claim after `Open`, by the holder**, at the outcome `oc` of `os.OpenFile`: the whole
claim (`crOut`), or the caller's part (`osCrOutO`). -/
def openOut (hd : OpenHold GF) (j : Ino) (b : GoString) (h : NamesH) (oc : Option (Nat × Nat × Ino)) :
    IProp GF :=
  match hd with
  | .caller _ => crOut j (.only [b]) b h (DFrac.own 1) oc
  | .inv Nb qo _ _ => osCrOutO j Nb b h qo oc
  | .file _ _ _ _ => iprop(⌜oc = none⌝)

/-- **The open database's state, by the holder**: all of the committed data (and, when the options
sync, `boltSyncs`); or half of it (the crash record holds the other), `boltSyncs` (crash mode's options
sync; #88 7448226247) and the update's `Q γ i`. Both with the writer right, unsynced (`boltWr γ 1 false`, R4-A). -/
def openGot (hd : OpenHold GF) (γ : BoltName) (i : Ino) (D : Data) : IProp GF :=
  match hd with
  | .caller sy => iprop(boltState γ 1 D ∗ boltCloser γ ∗ boltWr γ 1 false ∗ (⌜sy = true⌝ -∗ boltSyncs γ))
  | .inv _ _ _ Q => iprop(boltState γ (1 : Qp).half D ∗ boltCloser γ ∗ boltWr γ 1 false ∗ boltSyncs γ ∗ Q γ i)
  | .file sy _ _ _ => iprop(boltState γ 1 D ∗ boltCloser γ ∗ boltWr γ 1 false ∗ (⌜sy = true⌝ -∗ boltSyncs γ))

end vocab

/-- **`2 ^ 29` threads meet `Open.spec`'s `2 ^ 30 - 1`** (B10, #88): the instance for callers stated
under the B1 power of two (etcd's backend, `mvccfull`). -/
instance threadBoundLe_open {GF : BundledGFunctors} [ThreadGS GF] [ThreadBoundLe GF (2 ^ 29)] :
    ThreadBoundLe GF (2 ^ 30 - 1) :=
  ThreadBoundLe.weaken (2 ^ 29) (by decide)

end bbolt
end EtcdGrove
end Perennial
