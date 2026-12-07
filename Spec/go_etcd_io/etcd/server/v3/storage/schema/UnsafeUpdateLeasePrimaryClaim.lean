/-
`schema.UnsafeUpdateLeasePrimaryClaim(tx, number, member)` (the lease-timing fix, `server/storage/schema/lease.go` at
etcd `7da211ad` (lease-fix3); lease timing S5 stage B, #90, 2026-12-07, ledger 2026-12-07). Lean-first (no Rocq counterpart).

The Go (etcd fork):
    func UnsafeUpdateLeasePrimaryClaim(tx backend.UnsafeReadWriter, number uint64, member uint64) {
      bs := make([]byte, 16)
      binary.BigEndian.PutUint64(bs[:8], number)
      binary.BigEndian.PutUint64(bs[8:], member)
      tx.UnsafePut(Meta, MetaLeasePrimaryClaimName, bs)
    }
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `UnsafeUpdateLeasePrimaryClaim(tx, number, member)`: one `tx.UnsafePut(Meta, leasePrimaryClaim, bs)` of the 16 bytes
`u64Be number ++ u64Be member` (a fresh slice, handed to the put): given the caller's triple of that put on the batch
transaction `tx`, from `R` to `Q`, it runs it. What the backend gives, nothing more (the caller's put triple is the
backend's `UnsafePut` under its batch lock). -/
abbrev schema.UnsafeUpdateLeasePrimaryClaim.spec : Prop :=
  ∀ (tx : GoInterfaceOk) (R Q : IProp GF) (number member : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ R ∗
      □ (∀ (b : GoInterface) (key val : GoSlice),
        {{ globalAddr schema.Meta ↦□ b ∗ key ↦*□ schema.leasePrimaryClaimKeyBytes ∗
            val ↦* (u64Be number ++ u64Be member) ∗ R }}
          (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #b)) (Val #key)) (Val #val))
        {{ RET #(); Q }}) }}
    (App (App (App (Val (@! schema.UnsafeUpdateLeasePrimaryClaim)) (Val #(GoInterface.ok tx)))
      (Val #number)) (Val #member))
  {{ RET #(); Q }}

end spec

end EtcdGrove
end Perennial
