/- Lean-first (no Rocq counterpart).

`rollback(tx)`: `tx.Rollback()` of the open transaction `tx` (W3c); its error arm (a panic) is unreachable
(`Tx.Rollback.spec` returns nil). The transaction is done; a read-only one gives back its reader slot.
**B10:** the slot is `levelTok γ.lvl`; until `BoltName.lvl` exists the level is the parameter `l`, and
the text claims too much (any `l`): when B10 lands, `l` becomes `γ.lvl` (today `Tx.Rollback.spec` gives
`threadTok`). The server's uses are at level 1 (`db`, and defragmentation's `odb`).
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
    (T : bbolt.TxView) (l : Nat), -- B10: `l` becomes `γ.lvl`
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ 1 T }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback)) (Val #tx))
  {{ RET #(); bbolt.txDone tx ∗ (if T.rw then emp else levelTok l) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
