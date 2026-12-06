/- Lean-first (no Rocq counterpart).

`Check(d)`: the checker's machine. Over the log's and the clock's invariants and the checker's start
(`chkStart`: round `0`'s names, an empty round, and half of the clock at `(0, 0)`), and, if the server's
address is valid, its protocol: it never panics, and returns only if the address is not valid (Go's
`WellFormed`), under the time receipts' bound `2^60` (`checkRound`'s: porcupine's `HistOk`; interim, issue #88 comment
7454548154), with the live threads bounded and the caller's level token
`0` (`checkRound`'s).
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
abbrev Check.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] [ReceiptBoundLe GF (2 ^ 60)] (d : EDeployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ logCtx ∗ clkCtx ∗ chkStart ∗ (⌜addrOk d.Server' = false⌝ ∨ etcdapiAddr d.Server') ∗ levelTok 0 }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Check)) (Val #d))
  {{ RET #(); ⌜addrOk d.Server' = false⌝ ∗ levelTok 0 }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
