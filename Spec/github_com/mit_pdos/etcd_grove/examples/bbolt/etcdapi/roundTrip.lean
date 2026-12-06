/- Lean-first (no Rocq counterpart).

`roundTrip(c, b)`: sends the request whose body `b` holds and reads the answer. Over the checker's
end of a conversation (`convC c k rs ans`: requests `rs` written, each answered) and a next request `r`
the protocol allows (`reqsOk`, and `askedCommit` if it asks to commit): either the answer `x`, in a
fresh slice (the message to decode, `ok` set), the conversation one step further, and `x`'s facts
(`ansOk`: what the server did for `r`); or a failure (a nil message, `ok` unset), the connection given
up (`convDead`).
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
abbrev roundTrip.spec : Prop :=
  ∀ (c : GoInterface) (k : ConvNames) (rs : List Req) (ans : List Ans) (r : Req) (b : GoSlice)
    (dq : DFrac),
  reqsOk (rs ++ [r]) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ convC c k rs ans ∗ b ↦*{dq} encReq r ∗ commitAsked k (rs ++ [r]) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.roundTrip)) (Val #c)) (Val #b))
  {{ (a : EDec) (ok : Bool), RET (PairV #a #ok); b ↦*{dq} encReq r ∗
      ((⌜ok = true ∧ a.ok' = true⌝ ∗ ∃ x : Ans, convC c k (rs ++ [r]) (ans ++ [x]) ∗
          a.b' ↦* encAns x ∗ ansOk k rs.length x) ∨
        (⌜ok = false ∧ a.ok' = false⌝ ∗ a.b' ↦* ([] : List w8) ∗ convDead c)) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
