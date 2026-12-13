/-
**`store.hashByRev`'s spec as the API law `hashByRev.law`, linked** (#90 R2, 2026-12-14): the sealed law
(`Spec/.../mvcc/Api.lean`, `hashByRev.law := store.hashByRev.spec`) at mvcc's `Link`'s
`store.wp_hashByRev`, for the peer mux's `/members/hashkv` route (`hashKVHandler.ServeHTTP.wp_proof`'s
`hHBR`), which `etcd_dist.NewPeerHandler_dist.wp_proof` links. Beside `ApiResults` rather than in it, so that
its importers do not rebuild. A linking file (exempt from `etc/api-check.py`'s rules, as `ApiResults`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Link
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

namespace mvcc
namespace api

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvccApi_hashByRev_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    hashByRev.law (GF := GF) (hG := hG) :=
  mvcc.store.wp_hashByRev

end results

end api
end mvcc

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.mvcc.api.mvccApi_hashByRev_law_holds

end
