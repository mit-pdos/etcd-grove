/- Lean-first (no Rocq counterpart).

`checkRound(d, r)`: one round, its clients, its audit and porcupine's check. Over the server's
address, the log's and the clock's invariants, and what round `ρ + 1` starts from (`roundInv ρ r`,
`Witness.lean`), under the time receipts' bound `2^60` (it keeps the round's clock from wrapping, and the round's history
below porcupine's `HistOk` bound `2^60`, which `CheckOperations` needs; interim, issue #88 comment
7454548154: the top level's step bound is still to be matched), and with the live threads
bounded (`ThreadBoundLe GF (2^30)`: the round forks its clients in a loop of unbounded length, and the wait
group's counter, Go's `int32`, must stay below `2^31`) and the caller's level token `0` (deposited at each
`wg.Add`, as `etcd/dist/client`'s `CallAll`): it does not panic, and returns what round `ρ + 2` starts from (the history it also returns is not specified: `Check`
drops it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Witness
public import Perennial.ProgramLogic.Bounds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open github_com.anishathalye.porcupine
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
abbrev checkRound.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (d : EDeployment) (ρ : Nat) (r : ERound),
  receiptBound GF ≤ 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ etcdapiAddr d.Server' ∗ logCtx ∗ clkCtx ∗ roundInv ρ r ∗ levelTok 0 }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.checkRound)) (Val #d)) (Val #r))
  {{ (r' : ERound) (hs : GoSlice), RET (PairV #r' #hs); roundInv (ρ + 1) r' ∗ levelTok 0 }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
