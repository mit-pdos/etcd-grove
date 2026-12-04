/-
`http.NotFound(w, r)` (#85: `etcdhttp.newPeerHandler` registers it at `/`). Translated
(`Code/net/http.toml`), proved in `Proof/net/http/NotFound.lean` over `http.Error`'s spec.
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

-- `http.notFoundBody` (`"404 page not found\n"`, the newline `http.Error` adds) is `Boundary.lean`'s (#84 O-2).

/-- `http.NotFound(w, r)` before any write (`server.go:2394`, go1.27.3: `Error(w, "404 page not
found", StatusNotFound)`): the status `404` and the body `notFoundBody`, which the protocol must
admit; the request `r` is not read. -/
def http.NotFound.spec (H : http.HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (r : Loc) (a : GoString) (R : http.HReq) (γk : GName),
    ⊢ {{ http.respWriter H wr a R γk none [] ∗
          □ (H.proto a).resp R γk (W64 404) http.notFoundBody ∗ http.hdrsReady H wr a R none }}
        (App (App (Val (@! _root_.Perennial.net.http.NotFound)) (Val #wr)) (Val #r))
      {{ RET #(); http.respWriter H wr a R γk (some (W64 404)) http.notFoundBody }}

end spec

end EtcdGrove
end Perennial
