/-
`http.ListenAndServe(a, nil)` serving net/rpc over HTTP (`ListenAndServe.spec_rpc`): at the valid
address `a` (`addrOk`), which serves net/rpc behind the `CONNECT` handshake for `path`
(`rpcAddrP W a (connectReq path) connectAns`: its protocols, and the right to listen at it), the path
short enough that the `CONNECT` request line fits the server's read limit (`path.length ≤ 2 ^ 20`, as
`Serve.spec_rpc`), and `DefaultServeMux` routing the literal path `path` to an rpc handler at every
address of `A`, `a` among them (`muxRpc (globalAddr net.http.defaultServeMux) W A path`,
`MuxDefs.lean`; from `HandleHTTP`): it listens at `a` and serves the connections it accepts with
`DefaultServeMux` (a `nil` handler) until `Accept` fails, then returns its error; or returns
`net.Listen`'s error. It never panics. It needs net/http's server variables (`httpSrvEnv`) and takes
the calling goroutine's thread token, given back when it returns (as `Serve.spec_rpc`).

Proved (`Net/Proof/net/http/ListenAndServe.lean`, 2026-12-01) over `Server.ListenAndServe`'s code
(`Server__ListenAndServe.lean`: `shuttingDown` false on the fresh server, `a` not `""`, `net.Listen`,
then `Server.Serve`) and `DefaultServeMux`'s dispatch (`srvAddrH_nil_rpcAddr`). What go-craq's
coordinator and chain nodes call (`http.ListenAndServe(addr, nil)`, after `rpc.HandleHTTP`); until
then craq's statement premise `RpcHttpServe` (`craq-plain-plan.md`, §7 Q1). Lean-first.
-/
module

public import Net.Proof.net.http.MuxDefs
public import Net.Proof.net.http.PkgInit
public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace net.http

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : net.http.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev ListenAndServe.spec_rpc : Prop :=
  ∀ (W : net.rpc.RpcWorld GF) (A : GoString → Prop) (a path : GoString),
    litPattern path → path.length ≤ 2 ^ 20 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ httpSrvEnv (GF := GF) ∗
      ⌜addrOk a = true ∧ A a⌝ ∗
      net.rpc.rpcAddrP (Gg := hG.goose_globalGS) W a (net.rpc.connectReq path) net.rpc.connectAns ∗
      muxRpc (GF := GF) (hG := hG) (globalAddr net.http.defaultServeMux) W A path ∗
      threadTok }}
    (App (App (Val (@! net.http.ListenAndServe)) (Val #a)) (Val #(interface.nil : GoInterface)))
  {{ (err : GoInterface), RET #err; threadTok }}

end spec

end net.http
end Perennial
