/-
`os.Getenv`'s linked result (env80, 2026-12-02): its proof over `syscall.Getenv`'s, over `syscall.envGet`'s
and Perennial's `internal.gomodel.Choose`, for the package initializers that call it (`etc/gen-init.py`:
k8s's `cacher/consistency`, `storage/etcd3`, `client-go/tools/cache`, grpc's `internal/binarylog`).
-/
module

public import Proof.os.Getenv
public import Proof.syscall.Getenv
public import Proof.syscall.envGet
public import Perennial.Proof.internal.gomodel.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.os.Assumptions]

theorem os.Getenv.wp_linked : os.Getenv.spec (GF := GF) (hG := hG) :=
  os.Getenv.wp_proof (syscall.Getenv.wp_proof syscall.envGet.wp_proof _root_.Perennial.internal.gomodel.wp_Choose)

end linked

end EtcdGrove
end Perennial
