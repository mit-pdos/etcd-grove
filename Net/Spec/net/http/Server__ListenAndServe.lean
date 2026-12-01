/-
`s.ListenAndServe()` (the model's `server.go`) on the server `s` as `http.ListenAndServe` makes it
(`srvConst`, `srvDflt`, `srvServe`, `srvServeRest`, as `Server.Serve.spec`: no TLS, no hooks, no
`BaseContext`/`ConnContext`, no error log, never shut down; its `Addr` the address `la`), by the
holder of the right to listen at `la` (`listenOk la`, and `net.Listen.spec`'s update over `la`'s
listening tokens, `lisToks`), whose every address `a` the listener takes serves net/rpc's `CONNECT
path` handshake (`srvAddr s a (P a) (Q a) path`, `path` a `reqPath` of at most `2^20` bytes): not
shutting down (`shuttingDown()` false), it listens at `la` (`net.Listen("tcp", la)`; `la` is not
`""`, so `":http"` is never substituted) and returns `Listen`'s error, or serves the listener with
`s.Serve` (`Server.Serve.spec`) and returns its error. It never panics. Proved in
`Net/Proof/net/http/Server__ListenAndServe.lean`.
-/
module

public import Net.Proof.net.http.ServeLoopDefs
public import Perennial.Proof.log.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace net.http

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem' : net.http.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev Server.ListenAndServe.spec : Prop :=
  ∀ (s : Loc) (la : GoString) (P Q : GoString → Proto GF) (path : List w8),
  reqPath path → path.length ≤ 2 ^ 20 →
  {{ httpEnv ∗ readEnv ∗ serveEnv ∗ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isPkgInit (PROP := IProp GF) pkg_id.log ∗ isPkgInit (PROP := IProp GF) pkg_id.net ∗
      srvConst s ∗ srvDflt s ∗ srvServe s ∗ srvServeRest s ∗ ctxKeys ∗ wPools ∗ rPool ∗
      (∃ tm : time.Time, globalAddr net.http.aLongTimeAgo ↦□ tm) ∗
      structFieldRef net.http.Server go!"Addr" s ↦□ la ∗ ⌜listenOk la = true⌝ ∗
      (|={⊤,∅}=> lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) la ∗
        (lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) la ={∅,⊤}=∗ True)) ∗
      (□ ∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → srvAddr s a (P a) (Q a) path) }}
    (App (Val (s @!! go.GoType.PointerType net.http.Server.ty @!! go!"ListenAndServe")) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

end spec

end net.http
end Perennial
