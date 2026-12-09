/- Lean-first (no Rocq counterpart).

# `wal.Create`'s two client updates (hNS H7, N6; `notes/n3/h7-specs.md` §N6, ledger "hNS H7 N6" rev. 2-5 and
"hNS H7 N6/N8 rev. 7")

The vocabulary of `wal.Create.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`): the rename's update
(`walCreateU`, plain: a crash-aware update cannot commit at an `os` step, ledger rev. 7) and the end update
(`walCreateEnd`, crash-aware, committed at a ghost step after `pdir.Close`'s success).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs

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

/-- `Create`'s rename (`wal.go:227`): the incarnation chosen at the step (`∃∃ i`); no WAL, or a view `o` the client
allows (`Pv o`), becomes the fresh WAL, clean (`walCleanI`, minted at the commit). Plain (hNS H7, N6; ledger "hNS H7
N6/N8 rev. 7": the commit is inside `os.Rename`'s step, where `notCrashed` is not lent). -/
def walCreateU (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := W) dir i o ∗ ⌜Pv o⌝ }> @ WalFs.walAuMask, ∅
    <{ WalFs.walDiskAtI (W := W) dir i (walDurFresh md) ∗ WalFs.walCleanI (W := W) dir i, COMM Q1 i }>)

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
