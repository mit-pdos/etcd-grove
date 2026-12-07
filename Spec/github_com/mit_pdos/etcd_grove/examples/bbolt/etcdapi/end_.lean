/- Lean-first (no Rocq counterpart).

`end(tx, commit)`: ends the open transaction `tx` of the server's database `c.γ` (W3c). Without
`commit`: `rollback`, `codeOK`, a read-only transaction's reader slot back (`levelTok c.γ.lvl`,
B10, as in `rollback.spec`; a writer's share of bbolt's writer right, unsynced, R4-A). With `commit`: `tx.Commit()` over the commit LP
(`srvCommit.law`, the note's §B) for the operation `tok`'s transaction `t` (writable, committing, asked
to: `askedCommit`, its commit event still to come: `lpC`), whose data `T.cur` is `t` run from the base
(`runTxnA`): `codeOK` or `codeErr`; on `codeOK` the commit event is durable (`Commit`'s synced mark,
`srvRaise.law`): the log, for good, ends with `tok`'s commit of `t` at a reading `τ`, on the data
`T.base`. Either way the transaction is done and the reader's fraction of the cell comes back.
On `Commit`'s uncommitted error arm the cell comes back untouched: `Tx.Commit.spec`'s resource-to-update form
(ledger 2026-12-06, #88 7457087572) takes the cell, `lpC tok` and `askedCommit tok t` as its `R` and
`srvCommit.law` as the wand, applied only at the commit point, and hands `R` back when the update did not fire
(resolving the note's "W3b–e texts", open question 1).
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
abbrev «end».spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (cm : Bool) (g : Nat)
    (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (t : TxnA) (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx c.γ 1 T ∗
      (if cm then iprop(⌜T.rw = true ∧ t.writable = true ∧ t.commit = true ∧
          T.cur = (runTxnA T.base t).1 ∧ valsNE T.cur⌝ ∗
        srvGenCtx g sn c ∗ srvCell sn q (.live c) ∗ lpC tok ∗ askedCommit tok t) else emp) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.«end»)) (Val #tx)) (Val #cm))
  {{ (code : w8), RET #code; bbolt.txDone tx ∗
      (if cm then iprop(srvCell sn q (.live c) ∗ ⌜code = cOK ∨ code = cErr⌝ ∗
          (⌜code = cOK⌝ → ∃ (es : List Ev) (τ : Clk), evDur (es ++ [Ev.commit tok t τ]) ∗ clkLb τ ∗
            ⌜stEnd es = T.base⌝))
       else iprop(⌜code = cOK⌝ ∗ (if T.rw then iprop(∃ q, bbolt.txWr tx c.γ q ∗ bbolt.boltWr c.γ q false)
         else levelTok c.γ.lvl))) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
