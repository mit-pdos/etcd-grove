/-
`net/http`'s package instance (prove-http3, 2026-11-21; until then in the server's
`apply/Base.lean`, which imports this file). Its fact (`httpInit`; until #85 T0, 2026-12-04, `True`):
`ErrUseLastResponse` holds its `errors.New("net/http: use last response")` error (translated since T0:
etcd's `getClusterFromRemotePeers` returns it from its `CheckRedirect`). net/http is otherwise translated
names-only but for its constants, `StatusText`, `Header.Set`/`Get`, `NotFound`, `HandlerFunc.ServeHTTP`
and (T1) the type `Client`; its translated imports are `net/textproto` (`Proof/net/textproto/Base.lean`)
and `time` (Perennial's) and `net/url` (T1), and (etcd-grove#94 pinH, 2026-12-16: imported so that the type `Request`
is translated) `context`, `io` (Perennial's), `crypto/tls` and `mime/multipart` (names only), whose facts
`isPkgInit pkg_id.net.http` carries.
-/
module

public import GeneratedProof.net.http
public import Proof.net.textproto.Base
public import Proof.errors.NewVar
public import Perennial.Proof.time.Base
public import Proof.net.url.PkgInit
public import Perennial.Proof.context.Base
public import Perennial.Proof.io.Base
public import Proof.crypto.tls.PkgInit
public import Proof.mime.multipart.PkgInit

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
