/-
**grpc's `EnableTracing` is `false` for good** (`tracingOff`; #102, 2026-12-25).

etcd's `main` starts with `grpc.EnableTracing = false`, and grpc reads the variable with no synchronization in `NewServer`, under `Serve` and in
every call attempt. So grpc's package fact cannot make it read-only (the store would have no proof), and whoever enters grpc must show that
nobody can store any more: `tracingOff`. It comes from one of two:

* the program's start is over (`startOver`; etcd's own `main`): `tracingOff_of_startOver` (`cache/v3/Base.lean`);
* a package of `grpcFixers` is initialized: its package fact has `tracingOff`. etcd's `main` imports none of them, so its table says that none is
  initialized, which is what its store needs. They are packages of programs that are clients only, or that never run etcd's `main`.

`examples/lib/etcdstart` is not one of them, though every example's client is made there: a deployed member's program (`examples/etcd/dist/server`) imports it and
runs etcd's `main`. Its client constructors take `tracingOff` as a premise.
-/
module

public import Proof.runtime.FixCell
public import Code.google_golang_org.grpc

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The packages whose initializer makes grpc's `EnableTracing` read-only for good. No program that runs etcd's
`main` may import any of them (`memberStore.server_off`, for the deployed member's package; `Stage1.server_pkgInit_off`, `etcdmain.pkgInit_off`). -/
def grpcFixers : List GoString :=
  [go!"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote", go!"github.com/mit-pdos/etcd-grove/examples/etcd/dist/putget",
   go!"github.com/mit-pdos/etcd-grove/examples/etcd/auth", go!"github.com/mit-pdos/etcd-grove/examples/etcd/leaseN",
   go!"github.com/mit-pdos/etcd-grove/examples/lib/grpcdriver",
   go!"go.etcd.io/etcd/etcdutl/v3/snapshot", go!"raxos/replica/src"]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **grpc's `EnableTracing` is `false` and nobody writes it any more** (persistent). -/
def tracingOff : IProp GF :=
  iprop(globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing ↦□ false)

instance tracingOff_persistent : Persistent (tracingOff (GF := GF)) := by
  unfold tracingOff; infer_instance

/-- **`wp_package_init_lb` for a package of `grpcFixers`**, whose fact `J` may use `tracingOff`. -/
theorem wp_package_init_lb_tracing (pkg_name : GoString) [PkgInfo pkg_name] (f x : Binder) (body : Expr) (g : GoString → IProp GF)
    (J : IProp GF) [Persistent J] (Φ : val → IProp GF) (σ0 : GMap GoString Bool) (hS : pkg_name ∈ grpcFixers) (heq : g pkg_name = J) :
    let init_func := RecV f x body
    iprop(ownInitLb g σ0 ∗
      (ownInitLb g σ0 -∗
        WP (App (Val init_func) (Val #())) {{ v', ⌜v'.isPanic = false⌝ ∗ □ (tracingOff -∗ J) ∗
          fixCell grpcFixers (globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) false ∗ ownInitLb g σ0 }}))
    ⊢ iprop((ownInitLb g σ0 ∗ J -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) :=
  wp_package_init_lb_fix pkg_name f x body g J Φ σ0 grpcFixers hS _ false heq

/-- **`wp_package_init_resL` for a package of `grpcFixers`**, whose fact `J` may use `tracingOff`. -/
theorem wp_package_init_resL_tracing (pkg_name : GoString) [PkgInfo pkg_name] (f x : Binder) (body : Expr) (g : GoString → IProp GF)
    (J : IProp GF) [Persistent J] (Φ : val → IProp GF) (L : List (GoString × IProp GF)) (hS : pkg_name ∈ grpcFixers) (heq : g pkg_name = J) :
    let init_func := RecV f x body
    iprop(ownInitResL g L ∗
      (ownInitResL g L -∗
        WP (App (Val init_func) (Val #())) {{ v', ⌜v'.isPanic = false⌝ ∗ □ (tracingOff -∗ J) ∗
          fixCell grpcFixers (globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) false ∗ ownInitResL g L }}))
    ⊢ iprop((ownInitResL g L ∗ J -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) :=
  wp_package_init_resL_fix pkg_name f x body g J Φ L grpcFixers hS _ false heq

end defs

end EtcdGrove
end Perennial
