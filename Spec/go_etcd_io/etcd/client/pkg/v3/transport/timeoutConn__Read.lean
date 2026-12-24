/-
`timeoutConn.Read(b)` (`timeout_conn.go`) with no read timeout (`readTimeout ≤ 0`): the wrapped connection's `Read`, with its contract
(`connReadOk`).

With a read timeout it sets a new deadline before each `Read`, so a `Read` may return bytes after one that timed out, with no
`SetReadDeadline` of the server between them: not what a server needs (`Proof/net/ListenerOk.lean`), and net/http then runs a handler on a
request nobody sent. There is no spec for that case: etcd's peer listener (`embed`, 5 s) is not covered.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.timeoutConn.Read.spec : Prop :=
  ∀ (cii : GoInterfaceOk) (wt rt : w64) (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (k : Nat) (e : RdSt)
    (R : List w8) (p : GoSlice) (xs : List w8), sint.Z rt ≤ 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ connReadOk cii S Rd ∗
      ⌜0 < xs.length⌝ ∗ S k ∗ Rd e R ∗ p ↦* xs }}
    (App (Val (({ Conn' := GoInterface.ok cii, writeTimeout' := wt, readTimeout' := rt } : transport.timeoutConn)
      @!! transport.timeoutConn.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      connReadPost S Rd k e R p xs n err }}

end spec

end EtcdGrove
end Perennial
