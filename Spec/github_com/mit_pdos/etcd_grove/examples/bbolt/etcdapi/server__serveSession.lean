/- Lean-first (no Rocq counterpart).

`s.serveSession(tx, w, c)`: serves the session of the conversation `k` on `c` (W3d), after its `Begin(w)`
was answered `codeOK` (`convS c k [begin w] [code cOK]`: its base `B`, `baseIs`), with its transaction
`tx` begun at `B` (writable iff `w`; `B`'s values non-empty). Each `reqOp` is run (`runOp`) and answered
(`ansOk`'s `op` row: the result of the session's operations so far, run from `B`); the `reqEnd`
commits (a writable session, if asked: `end` over the commit LP, with the session's commit token
`lpC`) or rolls back, and is answered; any other request, or a failed or idle connection, rolls back.
Within a reader's share of `s`. Levels (B10): the thread holds its levels from 2 (a snapshot's
database), and a writable session's level 1 (a read-only session's is the transaction's reader slot,
which its `Rollback` gives back): levels from 1 come back; `3 ≤ threadBound GF`: level 2 exists (#88 7454063464). The connection is given back
(to be closed), without its conversation: a `send` that fails partway leaves the stream at no whole number
of answers' frames (#88 7454609551 (A)).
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
abbrev server.serveSession.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s tx : Loc) (w : Bool) (c : GoInterface) (g : Nat) (sn : SrvNames)
    (cfg : DbCfg) (q : Qp) (k : ConvNames) (B : Data),
  3 ≤ threadBound GF → Fs.FsNoErr → valsNE B →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvShare s g sn cfg q ∗ srvSnap s ∗
      bbolt.boltTx tx cfg.γ 1 (if w then bbolt.TxView.wr B else bbolt.TxView.ro B) ∗ baseIs k B ∗
      convS c k [Req.begin w] [Ans.code cOK] ∗
      (if w then iprop(lpC k.tok ∗ levelTok 1) else emp) ∗ -- level 1 is `cfg.γ.lvl`
      threadTokFrom 2 }}
    (App (App (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"serveSession")) (Val #tx)) (Val #w)) (Val #c))
  {{ RET #(); srvShare s g sn cfg q ∗ threadTokFrom 1 ∗
      ∃ (cn : Nat) (a : GoString), net.isConn c cn true a }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
