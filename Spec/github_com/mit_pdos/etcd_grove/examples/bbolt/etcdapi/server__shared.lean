/- Lean-first (no Rocq counterpart).

`s.shared(ops)`: the operations `ops` in one read-only transaction (`Begin(false)` over the read LP
`srvRead.law`, the raise at its return) shared by one goroutine per operation (each `runOp` on a fraction
of the transaction, collected by the wait group before `rollback`), for the operation `tok` of a
`reqShared ops` (W3c). Within a reader's share of `s`, with the operation's read token and its call:
`codeOK` and a fresh `[]Result` of `rs`, or `codeErr` (`Begin` failed); a success carries the read
event (`knownEv` of `⟨false, ops, false⟩`). The calling thread lends levels from 1 (B10: the
transaction's reader slot at level 1); each goroutine pays a snapshot's level 2 from its own token; `3 ≤ threadBound GF`: level 2 exists (#88 7454063464).
On `Begin(false)`'s error arm the returned read update is committed by the server itself (the cell
comes back, with a harmless read event). **The proof needs a law for `valsNE`** of the data read (open
question 3).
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
abbrev server.shared.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s : Loc) (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok)
    (opsl : GoSlice) (ops : List EOp) (dq : DFrac),
  3 ≤ threadBound GF → (∀ o ∈ ops, opOk false o) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvShare s g sn c q ∗ srvSnap s ∗ lpR tok ∗ (∃ τc : Clk, tokCall tok τc) ∗ opsl ↦*{dq} ops ∗
      threadTokFrom 1 -- the transaction's reader slot at level 1 (`c.γ.lvl`), a snapshot's at 2
      }}
    (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"shared")) (Val #opsl))
  {{ (code : w8) (rsl : GoSlice), RET (PairV #code #rsl); srvShare s g sn c q ∗ threadTokFrom 1 ∗
      opsl ↦*{dq} ops ∗ ∃ rs : List ResA, resultsOwn (DFrac.own 1) rsl rs ∗
        (⌜txnGood code ops rs⌝ → knownEv tok ⟨false, ops, false⟩ rs) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
