/- Lean-first (no Rocq counterpart).

**`Serve_dist.specOff` from `kvNR.law`** (#84 part 2, 2026-12-05; `notes/p2-serve.md` §8): `Serve_dist.wp_proofOff`
with its callees linked, `etcdstart.Serve.wp_proofAt` over the callees `etcdstart`'s `Link.lean` passes
`Serve.wp_proof` (`net.Listen.specProto` from `net.Listen.wp_proofProto` over Net's `Listen`, as `AdequacyMember`'s),
and `Serve_dist.servesOff_law_holds`. What is left is the KV entries' interface `Serve_dist.kvNR.law` (part (ii)).
Not wired into any `Link.lean` or top-level result: the `Serve_dist` axiom stays until `kvNR.law` is proved (the
swap recipe: `notes/p2-serve.md` §8).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOff
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServeAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.net.ListenProto

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`Serve_dist.specOff`, given the KV entries' no-refusal interface** (see the file header) and etcd's unary
interceptor's (`unaryNR.law`, the (ii) lead's S9; B, 2026-12-05). -/
theorem Serve_dist.specOff_of_kvNR
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG))
    (h_unaryNR : Serve_dist.unaryNR.law (GF := GF) (hG := hG)) :
    Serve_dist.specOff (GF := GF) (hG := hG) :=
  Serve_dist.wp_proofOff
    (etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds)
    h_kvNR h_unaryNR Serve_dist.servesOff_law_holds

end linked

end etcd_dist
end EtcdGrove
end Perennial
