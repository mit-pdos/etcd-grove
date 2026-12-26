/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp`, in namespace `go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp` like the generated
package (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp.toml`). Approved in shape, reviewed (#102 8088818225; real start-up, 2026-12-26).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- What `serveVars` runs once it has its two arguments (`debug.go:31`): `allowMethod`, a header, then `expvar.Do`, which prints every published variable with
`fmt.Fprintf`. **`opaque`, not a model: nothing here says what it does, and no axiom says it either.** So no proof can run the handler, **and none may need to**: this is
acceptable only while no proved program serves `/debug/vars` (coordinator-E, #102 8088818225). A proof that must run it needs the real body, with `expvar` and its `init`
translated, or a reviewed axiom; not a claim added here. `etc/stdlog-check.py` pins both definitions and fails on any new declaration that states something of `serveVars` or
of `serveVars.body`, in the modules that a result (`Link`, `Results`, ..) imports. -/
opaque serveVars.body [GooseExts] [GoGlobalContext] : val

/-- `server/etcdserver/api/etcdhttp/debug.go:31` `func serveVars(w http.ResponseWriter, r *http.Request)`: a function of two arguments. All that this says of it is
that it is a function, so that `serveVars`, as a value, is not a nil function: what `ServeMux.HandleFunc` needs. -/
def serveVars.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "w" (Lam "r" (App (App (Val serveVars.body) (Var "w")) (Var "r"))))

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp

end Perennial
