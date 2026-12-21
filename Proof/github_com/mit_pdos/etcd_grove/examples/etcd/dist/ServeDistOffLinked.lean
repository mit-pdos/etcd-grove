/- Lean-first (no Rocq counterpart).

**`Serve_dist.specOff` from `kvNR.law`** (#84 part 2, 2026-12-05; `notes/p2-serve.md` §8): `Serve_dist.wp_proofOff`
with its callees linked, `etcdstart.Serve.wp_proofAt` over the callees `etcdstart`'s `Link.lean` passes
`Serve.wp_proof` (`net.Listen.specProto` from `net.Listen.wp_proofProto` over Net's `Listen`, as `AdequacyMember`'s),
and `Serve_dist.servesOff_law_holds`. What is left is the KV entries' interface `Serve_dist.kvNR.law` (part (ii)).
`kvNR.law` is proved (`kvNRim_law_of`); `specOffN_holds` is the auth-off half of the theorem `Serve_dist.wp_proof`
(`ServeOnNCLinked.lean`, since 2026-12-19).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOff
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeKvNRLinked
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

/-- **`Serve_dist.specOff`, given the KV entries' no-refusal interface** (see the file header; etcd's unary
interceptor's, the (ii) lead's S9, comes with `grpcUpMAt`). -/
theorem Serve_dist.specOff_of_kvNR [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) :
    Serve_dist.specOff (GF := GF) (hG := hG) :=
  Serve_dist.wp_proofOff
    (etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds)
    h_kvNR Serve_dist.servesOff_law_holds

/-- **Theorem A's `Serve` (`Serve_dist.specCanonOffNone`), given the KV entries' no-refusal interface** (hServe H3,
2026-12-10): `Serve_dist.wp_proofOffNone` with the same callees as `specOff_of_kvNR`. Once `kvNR.law` is proved
(H4), this discharges theorem A's `hServe` (H5). -/
theorem Serve_dist.specCanonOffNone_of_kvNR [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) :
    Serve_dist.specCanonOffNone (GF := GF) (hG := hG) :=
  Serve_dist.wp_proofOffNone
    (etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds)
    h_kvNR Serve_dist.servesOff_law_holds

/-- **Theorem A's `Serve` (`Serve_dist.specCanonOffNone`), proved** (G1d): `specCanonOffNone_of_kvNR`
over `kvNRim_law_of` (`kvNR.law` = `kvNRim.law` now that grpc-prometheus's unary interceptor carries
`srvInterceptorNR`). -/
theorem Serve_dist.specCanonOffNone_holds [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions] :
    Serve_dist.specCanonOffNone (GF := GF) (hG := hG) :=
  Serve_dist.specCanonOffNone_of_kvNR Serve_dist.kvNRim_law_of

/-- **`Serve_dist.specOffN`, given the KV entries' no-refusal interface** (#98 srvd-off, 2026-12-19): `specOff_of_kvNR`
at `Serve_dist.specN`'s slots (`wp_proofOffN`). -/
theorem Serve_dist.specOffN_of_kvNR [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) :
    Serve_dist.specOffN (GF := GF) (hG := hG) :=
  Serve_dist.wp_proofOffN
    (etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds)
    h_kvNR Serve_dist.servesOff_law_holds

/-- **The auth-off half at `Serve_dist.specN`'s slots, proved** (#98 srvd-off, 2026-12-19): `specOffN_of_kvNR` over
`kvNRim_law_of`. -/
theorem Serve_dist.specOffN_holds [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions] :
    Serve_dist.specOffN (GF := GF) (hG := hG) :=
  Serve_dist.specOffN_of_kvNR Serve_dist.kvNRim_law_of

/-- **The auth-off half for any TTL contract** (narrow R1, 2026-12-21): `specOffN_holds`'s proof with `leaseTimeToLive`'s
contract the hypothesis `wp_ttl : leaseTimeToLive.specP Pre` in place of the linked one under `leasePeersOk`
(`wp_proofOffNP` over `servesOff_law_holdsP`); the member's `□ ∀ E, Pre s E` is `specOffNP`'s precondition. -/
theorem Serve_dist.specOffNP_holds [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (Pre : Loc → apply.AEnv GF → IProp GF)
    (wp_ttl : EtcdServer.leaseTimeToLive.specP (GF := GF) (hG := hG) Pre) :
    Serve_dist.specOffNP (GF := GF) (hG := hG) Pre :=
  Serve_dist.wp_proofOffNP Pre
    (etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds)
    Serve_dist.kvNRim_law_of (Serve_dist.servesOff_law_holdsP Pre wp_ttl)

/-- **`Serve_dist.specN` from its auth-on half** (#98 srvd-off, 2026-12-19; what the theorem
`Serve_dist.wp_proof` applies): `specN_of_split` with the auth-off half proved (`specOffN_holds`), under the deployment's
`leasePeersOk`, which the retired axiom's text lacked (coordinator-E #92 7587499593: false of Go without it). -/
theorem Serve_dist.wp_proof_of_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]
    (hlp : leasePeersOk) (hOn : Serve_dist.specOnN (GF := GF) (hG := hG)) :
    Serve_dist.specN (GF := GF) (hG := hG) :=
  Serve_dist.specN_of_split hlp hOn Serve_dist.specOffN_holds

end linked

end etcd_dist
end EtcdGrove
end Perennial
