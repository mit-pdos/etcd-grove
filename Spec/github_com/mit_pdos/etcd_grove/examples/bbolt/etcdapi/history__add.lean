/- Lean-first (no Rocq counterpart).

`history.add(txn, call, out, ret)`: records the operation. Over a client's right to record in round
`ρ`'s history (`histView`: the view part of its handle suffices), the transaction `x` and outcome `y` (read-only for good: the history keeps them, `ioRep`), the
record `r` they are (its times `call` and `ret`, its facts `recOk ρ r`: called in the round or an
earlier round's pending transaction, committing what it asked to or never asking, a known outcome's
event before its return, an unknown one returning at `never`), its token's `recTok`, and the
fraction `q'` its client parked when it was issued (`tokUnrec`): the right with `q'` back.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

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
abbrev history.add.spec : Prop :=
  ∀ (h : Loc) (ρ : Nat) (q q' : Qp) (x : ETxn) (y : EOutcome) (call ret : w64) (r : Rec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ histView h ρ q ∗ txnOwn DFrac.discard x r.t ∗ outOwn DFrac.discard y r.out ∗
      ⌜sint.Z call = (r.call : Int) ∧ sint.Z ret = (r.ret : Int)⌝ ∗ recOk ρ r ∗ recTok r.tok ∗
      tokUnrec ρ r.tok q' }}
    (App (App (App (App (h @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history.ty @!! go!"add") (Val #x)) (Val #call)) (Val #y)) (Val #ret))
  {{ RET #(); histView h ρ (q + q') }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
