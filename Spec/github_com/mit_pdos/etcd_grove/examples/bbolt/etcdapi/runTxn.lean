/- Lean-first (no Rocq counterpart).

`runTxn(s, txn)`: the state after the transaction `t` (a state value, read-only) and its
operations' results, fresh (`runTxnA`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev runTxn.spec : Prop :=
  ∀ (l : Loc) (D : Data) (x : ETxn) (t : TxnA) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateRep l D ∗ txnOwn dq x t }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.runTxn)) (Val #l)) (Val #x))
  {{ (l' : Loc) (rs : GoSlice), RET (PairV #l' #rs); txnOwn dq x t ∗
      stateRep l' (runTxnA D t).1 ∗ resultsOwn (DFrac.own 1) rs (runTxnA D t).2 }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
