/-
Lean-first (no Rocq counterpart).

**What the lease-timing workload reads of a transaction's responses** (`rangeVal`, `ownLost`;
`examples/etcd/dist/leasetiming`), over the client's model of a `*pb.TxnResponse`'s `Responses` (`OpRespM`,
`txnRespMsg`): the value of a range response's first key-value, and whether the ownership key's range response
finds it absent or under another lease. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

section defs
variable [GooseExts]

/-- **The response at `i`, if any, is a range response** (what `GetResponseRange`'s spec covers; the workload's
`rangeVal`/`ownLost` read only the responses of gets). -/
def rangeAt (rs : List OpRespM) (i : Nat) : Prop :=
  ∀ m, rs[i]? = some m → ∃ rev kvs more count, m = OpRespM.range rev kvs more count

/-- The value of the first key-value, `""` (`[]`) if none. -/
def firstVal : List EtcdKv → GoString
  | [] => []
  | kv :: _ => kv.value

/-- **`rangeVal`'s result**: the value of the first key-value of the range response at `i`, `""` if there is no
response at `i` or it has no key-value. -/
def rangeValOf (rs : List OpRespM) (i : Nat) : GoString :=
  match rs[i]? with
  | some (OpRespM.range _ kvs _ _) => firstVal kvs
  | _ => []

/-- **`ownLost`'s result**: the range response at `0` finds no key-value, or its first under a lease other than
`l`; `false` without a response. -/
def ownLostOf (rs : List OpRespM) (l : w64) : Bool :=
  match rs[0]? with
  | some (OpRespM.range _ [] _ _) => true
  | some (OpRespM.range _ (kv :: _) _ _) => decide (kv.lease ≠ l)
  | _ => false

end defs

end leasetiming
end EtcdGrove
end Perennial
