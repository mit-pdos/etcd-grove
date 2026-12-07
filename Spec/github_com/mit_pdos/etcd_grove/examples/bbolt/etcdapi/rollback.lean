/- Lean-first (no Rocq counterpart).

`rollback(tx)`: `tx.Rollback()` of the open transaction `tx` (W3c); its error arm (a panic) is unreachable
(`Tx.Rollback.spec` returns nil). The transaction is done; a read-only one gives back its reader slot.
The slot is `levelTok γ.lvl` (B10). A writer gives back its share of bbolt's writer right, unsynced (`txWr`,
`boltWr γ q false`; R4-A, #88 7467886194). The server's uses are at level 1 (`db`, and defragmentation's `odb`).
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
abbrev rollback.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ 1 T }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback)) (Val #tx))
  {{ RET #(); bbolt.txDone tx ∗ (if T.rw then iprop(∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) else levelTok γ.lvl) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
