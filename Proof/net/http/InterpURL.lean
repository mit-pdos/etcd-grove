/-
**`urlOf`'s shared interpretation** (etcd-grove#94 pinH H1v, 2026-12-16; `Interp.lean`): what the translated
`url.URL.String` returns for `url.URL{Scheme: "http", Host: host, Path: path}`. Untrusted.
STUB (lead): the url helper replaces the body by the real rendering (`escape` of the host, `EscapedPath` of the path)
and proves `URL.String` over the translated body (`Proof/net/url/URL__String.lean`).
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

/-- `urlOf`'s interpretation (STUB: to be the rendering of go1.27.3 `net/url/url.go`'s `URL.String`). -/
def urlOf.interp (host path : GoString) : GoString := go!"http://" ++ host ++ path

end http
end EtcdGrove
end Perennial
