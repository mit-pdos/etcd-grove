/- `healthGet(tr, hep, path)` (`examples/etcd/dist/client/health.go`): one `GET` of `http://hep/path`. The caller gives the
request's ticket, so that what the answer says is of its own request. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `healthGet(tr, hep, path)` at an address of the protocol `P` that admits a `GET` of `path` with the ticket `t`: if there
was an answer, its status is one `P` allows for that request. -/
abbrev healthGet.spec : Prop :=
  ∀ (tr : Loc) (hep path : GoString) (P : http.Proto GF) (t : GName),
  http.urlHostOk hep → path.head? = some (W8 47) → ¬ P.streamed (http.getReq hep path) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      healthTransport tr ∗ http.httpProtoAtG (Gg := hG.goose_globalGS) hep P ∗ http.reqTicket t ∗
      □ P.req (http.getReq hep path) t }}
    (App (App (App (Val (@! client.healthGet)) (Val #tr)) (Val #hep)) (Val #path))
  {{ (st : w64) (ok : Bool), RET (PairV #st #ok);
      ⌜ok = true⌝ → □ ∃ w, P.resp (http.getReq hep path) t st w }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
