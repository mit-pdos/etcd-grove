/- Lean-first (no Rocq counterpart).

`s.oneShot(w, commit, ops)`: the operations `ops` in a transaction of their own, for the operation `tok`
of a `reqTxn w commit ops` (W3c; the note's §E): `Begin(w)`, `runOp` of each, `end(tx, w && commit)`.
Within a reader's share of `s` (`srvShare`: `s.mu` read-held, the database open, generation `g`'s
context), with the operation's tokens (`lpR`, `lpC`: its events still to come; its call `tokCall`) and,
for a commit, `askedCommit` of the transaction: the code and a fresh `[]Result` of `rs`, whose success
(`txnGood`: `codeOK`, a result per operation, none `codeErr`) carries the operation's event
(`knownEv`, the first row of `ansOk`): durable, the results `ops` run on the data it read (a
read-only transaction: the read LP at `Begin(false)`'s update and the raise at its return), started from
(a writable one that does not commit: the writer's reset after `Begin(true)`), or committed from (one
that commits: the commit LP and the raise in `end`). The thread lends levels from 1 (B10: the
database's reader slot at level 1, a snapshot's at 2), given back; `3 ≤ threadBound GF`: level 2 exists (#88 7454063464). `Fs.FsNoErr` is `srvReset.law`'s
premise. On `Begin(false)`'s error arm the returned read update is committed by the server itself (a read
update's commit gives back what it took: the cell comes back, with a harmless read event of `tok`).
**The proof needs more than the laws give**: on `Commit`'s error arm the cell's fraction is inside the
returned commit update (open question 1); `runOp` needs `valsNE` of the data read (open question 3).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev server.oneShot.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s : Loc) (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok)
    (w cm : Bool) (opsl : GoSlice) (ops : List EOp) (dq : DFrac),
  3 ≤ threadBound GF → Fs.FsNoErr → (∀ o ∈ ops, opOk w o ∧ opFits o) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvShare s g sn c q ∗ srvSnap s ∗ lpR tok ∗ lpC tok ∗ (∃ τc : Clk, tokCall tok τc) ∗
      (⌜w = true ∧ cm = true⌝ → askedCommit tok ⟨true, ops, true⟩) ∗ opsl ↦*{dq} ops ∗
      threadTokFrom 1 -- `db`'s reader slot at level 1 (`c.γ.lvl`), a snapshot's at 2
      }}
    (App (App (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"oneShot")) (Val #w)) (Val #cm)) (Val #opsl))
  {{ (code : w8) (rsl : GoSlice), RET (PairV #code #rsl); srvShare s g sn c q ∗ threadTokFrom 1 ∗
      opsl ↦*{dq} ops ∗ ∃ rs : List ResA, resultsOwn (DFrac.own 1) rsl rs ∗
        (⌜txnGood code ops rs⌝ → knownEv tok ⟨w, ops, cm⟩ rs) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
