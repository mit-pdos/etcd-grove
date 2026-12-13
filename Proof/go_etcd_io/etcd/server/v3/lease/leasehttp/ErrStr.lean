/-
**`leasehttp`'s own `*errors.errorString`s are not `lease.ErrLeaseNotFound`** (moved down out of
`TimeToLiveHTTP.lean`, statement unchanged, #90 R2, 2026-12-12: `RenewHTTP`'s proof uses it too, and a proof module
imports no other proof module). Lean-first. Since the merge of R2 into the ka line (#90, 2026-12-13) the
theorem is `RenewErr.lean`'s (the ka line moved it there too, same text); this module only re-exports it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
public import Proof.errors.NewVarCell
public import Proof.errors.NewVar
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasehttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode


end EtcdGrove
end Perennial
