/-
`net/http`'s package instance (prove-http3, 2026-11-21; until then in the server's
`apply/Base.lean`, which imports this file). Its fact (`httpInit`; until #85 T0, 2026-12-04, `True`):
`ErrUseLastResponse` holds its `errors.New("net/http: use last response")` error (translated since T0:
etcd's `getClusterFromRemotePeers` returns it from its `CheckRedirect`). The package also initializes
`DefaultTransport` (#102 probing). The proof needs `net` for its dialer, `sync` and `sync/atomic`
for the transport, and `container/list` for the idle connection cache. The package fact keeps
`ErrUseLastResponse` alone. `strings` and `strconv` are `ParseHTTPVersion`'s (cmux's `HTTP1`, 2026-12-25). Callers passing a non-nil round tripper never read `DefaultTransport`.
-/
module

public import GeneratedProof.net.http
public import Proof.container.list.Base
public import Net.Proof.net.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Proof.net.textproto.Base
public import Proof.errors.NewVar
public import Perennial.Proof.time.Base
public import Proof.net.url.PkgInit
public import Perennial.Proof.context.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.log.Base
public import Proof.crypto.tls.PkgInit
public import Proof.mime.multipart.PkgInit
public import Perennial.Proof.strings.Base
public import Perennial.Proof.strconv.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace net.http

/-- The package's fact (see the file header). -/
def httpInit : IProp GF :=
  EtcdGrove.errorsNewVar ErrUseLastResponse go!"net/http: use last response"

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.net.http :=
  define_is_pkg_init httpInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.net.http :=
  build_get_is_pkg_init_wf

theorem httpInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.net.http ⊢ httpInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.net.http

end net.http

end init

end Perennial
