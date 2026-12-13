/- Lean-first (no Rocq counterpart).

# `wal.Create`'s two client updates (hNS H7, N6; `notes/n3/h7-specs.md` §N6, ledger "hNS H7 N6" rev. 2-5 and
"hNS H7 N6/N8 rev. 7")

The vocabulary of `wal.Create.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`): the rename's update
(`walCreateU`; (#92 R1 correction, prototype, superseding ledger rev. 7's plain update) in `osAUncX`'s shape: its
opening borrows the generation's `notCrashed` inside `os.Rename`'s and returns it, so a crash-aware client serves it)
and the end update
(`walCreateEnd`, crash-aware, committed at a ghost step after `pdir.Close`'s success).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.os.SharedAuX

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- `Create`'s rename (`wal.go:227`): the incarnation and the view chosen at the opening (`(i, o)`); no WAL, or a view
`o` the client allows (`Pv o`), becomes the fresh WAL, clean (`walCleanI`, minted at the commit), its layouts' `pre` `[]` for the rest of the generation
(`walPreZ`, option (A), WAL lead 39). (#92 R1 correction,
prototype) An `osAUncX`: its opening, inside `os.Rename`'s step, borrows the generation's `notCrashed` and returns it
(a plain `AU` is one, `walCreateX_of_au`). -/
def walCreateX (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) : IProp GF :=
  osAUncX (L := hG.goose_localGS)
    (fun p : Nat × Option WalDur => iprop(WalFs.walDirIsI (W := W) dir p.1 p.2 ∗ ⌜Pv p.2⌝))
    (fun p (_ : Unit) => iprop(WalFs.walDiskAtI (W := W) dir p.1 (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir p.1 ∗ WalFs.walPreZ (W := W) dir))
    (fun p _ => Q1 p.1) WalFs.walAuMask

/-- `walCreateX`'s accessor with `U` the abort's result: what `wal.Create.spec` takes of a resource `U` it hands back
as given when the rename has no effect (`□ (U -∗ walCreateU … U)`). -/
def walCreateU (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) (U : IProp GF) :
    IProp GF :=
  osAUncXPre (L := hG.goose_localGS)
    (fun p : Nat × Option WalDur => iprop(WalFs.walDirIsI (W := W) dir p.1 p.2 ∗ ⌜Pv p.2⌝))
    (fun p (_ : Unit) => iprop(WalFs.walDiskAtI (W := W) dir p.1 (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir p.1 ∗ WalFs.walPreZ (W := W) dir))
    (fun p _ => Q1 p.1) WalFs.walAuMask (fun _ => U) ()

/-- `walCreateX` is its own `U`. -/
theorem walCreateX_U (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) :
    walCreateX (W := W) dir md Pv Q1 ⊢ walCreateU (W := W) dir md Pv Q1 (walCreateX (W := W) dir md Pv Q1) :=
  osAUncX_unfold _ _ _ _

/-- **The plain rename update is a `walCreateX`** (`au_osAUncX2`). -/
theorem walCreateX_of_au (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) :
    AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝ }> @ WalFs.walAuMask, ∅
      <{ WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i ∗ WalFs.walPreZ (W := W) dir, COMM Q1 i }> ⊢
    walCreateX (W := W) dir md Pv Q1 :=
  au_osAUncX2 (L := hG.goose_localGS) (fun i o => iprop(WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝))
    (fun i _ => iprop(WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i ∗ WalFs.walPreZ (W := W) dir))
    (fun i _ => Q1 i) WalFs.walAuMask

/-- **The plain rename update gives `walCreateU` with itself as `U`** (`au_osAUncXPre2`): a plain client of
`wal.Create.spec`. -/
theorem walCreateU_of_au (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) :
    AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝ }> @ WalFs.walAuMask, ∅
      <{ WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i ∗ WalFs.walPreZ (W := W) dir, COMM Q1 i }> ⊢
    walCreateU (W := W) dir md Pv Q1
      (iprop(AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i ∗ WalFs.walPreZ (W := W) dir, COMM Q1 i }>)) :=
  au_osAUncXPre2 (L := hG.goose_localGS) (fun i o => iprop(WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝))
    (fun i _ => iprop(WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i ∗ WalFs.walPreZ (W := W) dir))
    (fun i _ => Q1 i) WalFs.walAuMask

/-- `Create`'s last step that can fail, `pdir.Close`'s success (`wal.go:279-283`), crash-aware: the client's commit
point, which may name the handle `w` (hNS H7, N6). It owns no part of the WAL (rev. 5): `Create` changes nothing
there, and a client that needs the fresh WAL's fragment at this point holds it itself. -/
def walCreateEnd (dir : GoString) (md : List w8) (Q1 : Nat → IProp GF) (Q2 : Nat → Loc → IProp GF) : IProp GF :=
  iprop(∀ (i : Nat) (w : Loc), Q1 i -∗ WalFs.walNamed (W := W) dir i -∗ WalFs.walLenLb (W := W) w dir i 0 -∗
    WalFs.walSyncedLb (W := W) dir i 0 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    AU <{ emp }> @ WalFs.walAuMask, ∅
      <{ emp, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q2 i w }>)

end defs

end EtcdGrove
end Perennial
