/-
Trusted models of the grpc model's choice points (`models/grpc/model_choose.go`;
`Code/google_golang_org/grpc.toml`'s `trusted`; #81 G0, 2026-12-02). They are the model's only
nondeterminism (`models/README.md`, "The grpc model": "its choice points are … the only
declarations of the package with a hand-written GooseLang body"), and each body below allows every
value the Go comment calls arbitrary, so the model has every behavior on either side of each choice;
it may also diverge where the arbitrary value is out of range, which partial correctness allows (as
`TrustedCode/go_etcd_io/bbolt.lean`'s `splitThreshold`). Their Go bodies (the common side, or random
with `GRPC_MODEL_CHOOSE=random`) are among these behaviors.

```go
func modelChoose() bool                                   // any boolean
func modelChooseN(n int) int                              // any index below n (n > 0); 0 if n <= 0
func modelChooseLength(n int) int                         // any non-negative int
func modelChooseMessage(def string, variants ...string) string  // any string
func modelChooseAddr(p *modelPicks, addrs []resolver.Address) int // any index below len(addrs)
func modelNoteDial(p *modelPicks, addr string) func(ok bool)      // records nothing: returns a no-op
```

`modelChooseN`'s Go body returns 0 when `n <= 0` (it never draws then), so the model does the same.
`modelChooseAddr` is called only with a non-empty `addrs` (`getTransportConn` fails first on an empty
list); on an empty list the model diverges, which excludes no behavior the Go code has there (its Go
body would then index out of range). `modelNoteDial`'s Go body only feeds `modelChooseAddr`'s Go
body (round-robin health), which the model's `modelChooseAddr` ignores.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.arbitraryString
public import Perennial.TrustedCode.internal.gomodel
public import Code.google_golang_org.grpc.resolver

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.grpc
section code
variable [GooseExts] [GoGlobalContext]

/-- `modelChoose()`: any boolean. -/
noncomputable def modelChoose.impl : val :=
  λ: <>, ArbitraryInt =⟨go.uint64⟩ #(W64 0)

/-- `modelChooseN(n)`: any index below `n` if `n > 0`, else `0`. -/
noncomputable def modelChooseN.impl : val :=
  λ: "n",
    if: "n" ≤⟨go.int⟩ #(W64 0) then #(W64 0)
    else
      let: "i" := ArbitraryInt in
      if: #(W64 0) ≤⟨go.int⟩ "i" then
        (if: "n" ≤⟨go.int⟩ "i" then (rec: "diverge" <> := "diverge" #()) #() else "i")
      else (rec: "diverge" <> := "diverge" #()) #()

/-- `modelChooseLength(n)`: any non-negative `int`. -/
noncomputable def modelChooseLength.impl : val :=
  λ: "n",
    let: "i" := ArbitraryInt in
    if: #(W64 0) ≤⟨go.int⟩ "i" then "i" else (rec: "diverge" <> := "diverge" #()) #()

/-- `modelChooseMessage(def, variants...)`: any string (`fmt.arbitraryString`). -/
noncomputable def modelChooseMessage.impl : val :=
  λ: "def" "variants", App (Val fmt.arbitraryString) (Val #())

/-- `modelChooseAddr(p, addrs)`: any index below `len(addrs)`. -/
noncomputable def modelChooseAddr.impl : val :=
  λ: "p" "addrs",
    let: "n" := App (App (Val (GoInstruction (FuncResolve go.len
      [(go.GoType.SliceType _root_.Perennial.google_golang_org.grpc.resolver.Address.ty)]))) (Val #()))
      (Var "addrs") in
    let: "i" := ArbitraryInt in
    if: #(W64 0) ≤⟨go.int⟩ "i" then
      (if: "n" ≤⟨go.int⟩ "i" then (rec: "diverge" <> := "diverge" #()) #() else "i")
    else (rec: "diverge" <> := "diverge" #()) #()

/-- `stuck()`: the model's not-modelled point (`model_choose.go`; models/README.md, "Not modelled:
stuck"), whose Go body is `select {}`. Its model is Perennial's `internal.gomodel.Stuck.impl`
(`Panic "not modelled"`: no behaviour, a stuck panic no `recover` catches and no WP rule steps), as
the other Go models' stubs (`TrustedCode/encoding/json.lean`): the model calls it only where it does
not model grpc-go (`model_choose.go`'s list), so it is less defined than grpc-go there, never more.
Not the Go body's blocking `select {}`, whose WP (precondition `True`) would prove anything after it. -/
noncomputable def stuck.impl : val := internal.gomodel.Stuck.impl

/-- `modelNoteDial(p, addr)`: a function that does nothing. -/
noncomputable def modelNoteDial.impl : val :=
  λ: "p" "addr", (λ: "ok", #())

end code
end google_golang_org.grpc

end Perennial
